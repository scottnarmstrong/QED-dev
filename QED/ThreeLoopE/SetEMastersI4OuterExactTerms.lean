/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactKernel

/-!
# Set (e), master I₄: evaluation of the weighted P1 endpoint

The checked weights and atom lists give the same finite primitive
as the real partial fractions in each sector. This identification
is independent of the method used to normalize the finite expression.
-/

@[expose] public section

open Polynomial

namespace QED.ThreeLoopE

abbrev I4ExactP1Term := I4ExactFiniteValue × I4OuterWeight × I4OuterAtom

/-- Multiply the checked rational weights with the checked coefficients of the atoms. -/
def i4ExactCross (w : List (I4ExactRational × I4OuterWeight)) (a : I4ExactAtomList) :
    List I4ExactP1Term :=
  w.flatMap fun p => a.map fun q => (.mul (.rational p.1) q.1, p.2, q.2)

/-- The weighted atom list in the same order as the scalar primitive. -/
def i4ExactP1Terms (j : I4OuterSector) : List I4ExactP1Term :=
  let terms := fun g => i4ExactCross (i4ExactWeightData j g) (i4ExactKernelAtoms g)
  terms .a ++ terms .b ++ terms .bZero ++ terms .bLeft ++ terms .bRight ++ terms .bProd ++
    terms .jLeft ++ terms .jLeftComp ++ terms .jRight ++ terms .jRightComp

private theorem i4_exact_cross_sound (y : ℝ)
    (w : List (I4ExactRational × I4OuterWeight)) (a : I4ExactAtomList) :
    ((i4ExactCross w a).map fun q => (q.1.value y, q.2)) =
      i4OuterCross (w.map fun q => (q.1.value y, q.2)) (a.map fun q => (q.1.value y, q.2)) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨c, b⟩ := p
    have H :
        (List.map (fun q => (q.1.value y, q.2))
          (a.map fun (q : I4ExactFiniteValue × I4OuterAtom) =>
            (I4ExactFiniteValue.mul (.rational c) q.1, b, q.2))) =
          (List.map (fun (q : ℝ × I4OuterAtom) => (c.value y * q.1, b, q.2))
            (a.map fun q => (q.1.value y, q.2))) := by
      simp only [List.map_map, Function.comp_def, I4ExactFiniteValue.value]
    change ((a.map _ ++ i4ExactCross w a).map _) =
      (List.map _ (a.map _) ++ i4OuterCross (w.map _) (a.map _))
    rw [List.map_append, H, ih]

theorem i4_exact_p1_terms_sound {y : ℝ} (hy : 0 < y) (j : I4OuterSector) :
    ((i4ExactP1Terms j).map fun q => (q.1.value y, q.2)) =
      i4P1OuterTerms j (y / (1 + 2 * y)) := by
  simp only [i4ExactP1Terms, i4P1OuterTerms, List.map_append, i4_exact_cross_sound,
    i4_exact_weight_data_sound hy, i4_exact_kernel_atoms_sound hy]

/-- Checked finite part of the full primitive at one endpoint. -/
def i4ExactP1Endpoint (j : I4OuterSector) (e s : I4ExactRational) : Option I4ExactFiniteValue :=
  i4ExactSum (fun q => (i4ExactAtomValue q.2.1 q.2.2 e s).map (.mul q.1)) (i4ExactP1Terms j)

theorem i4_exact_p1_endpoint_sound {y : ℝ} (hy : 0 < y)
    (j : I4OuterSector) {e s : I4ExactRational} {F : I4ExactFiniteValue}
    (hs : s.value y = 1 ∨ s.value y = -1) (h : i4ExactP1Endpoint j e s = some F) :
    (i4P1OuterPrimPolynomial j (y / (1 + 2 * y)) (e.value y) (s.value y)).coeff 0 =
      F.value y := by
  rw [i4_p1_outer_prim_finite _ _ _ _ hs, ← i4_exact_p1_terms_sound hy, List.map_map]
  refine i4_exact_sum_sound (f := fun q : I4ExactP1Term =>
    (i4ExactAtomValue q.2.1 q.2.2 e s).map (.mul q.1))
    (g := fun q => q.1.value y *
      i4OuterAtomFinite q.2.1 q.2.2 (y / (1 + 2 * y)) (e.value y) (s.value y))
    (u := i4ExactP1Terms j) ?_ h
  intro q T hT
  obtain ⟨A, hA, hT⟩ := Option.map_eq_some_iff.mp hT
  rw [← hT]
  change q.1.value y * i4OuterAtomFinite q.2.1 q.2.2 _ _ _ = q.1.value y * A.value y
  rw [i4_exact_atom_value_sound hy hs hA]

end QED.ThreeLoopE

end
