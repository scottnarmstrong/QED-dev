/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.TableBare
public import QED.FourLoop.SetFour.TraceSum

/-!
# The checked sum of the lists of the group IV(c)

* `placeParts`: the eight lists of a group with the coefficients `placeCoef`;
* `mergedLists`: a successful check for each group gives merged lists;
* `bareU_re_packed`: **the eight diagrams and the two counterterms are the value of the packed
  target**, if the checks succeed and the lists are those of the eight traces.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.TraceKernel (Tab Tabs)
open QED.FourLoop.TraceModel QED.FourLoop.LoopB.Table
open QED.FourLoop.SetThree.Num (Dims)

namespace QED.FourLoop.LoopC

/-- The eight lists with their coefficients, each a sum of at most `2 ^ n` lists. -/
def placeParts (n : ℕ) (l : Fin 8 → Tabs) : Parts :=
  .plain (.mk false 4 [3]) n (l 0) <| .plain (.mk false 4 [3]) n (l 1) <|
  .plain (.mk false 2 [3]) n (l 2) <| .plain (.mk false 2 [3]) n (l 3) <|
  .plain (.mk false 4 [3]) n (l 4) <| .plain (.mk false 1 [1, 2]) n (l 5) <|
  .plain (.mk true 1 [1, 2]) n (l 6) <| .plain (.mk true 1 [1, 2]) n (l 7) .nil

theorem placeParts_ok (n : ℕ) (l : Fin 8 → Tabs) : (placeParts n l).Ok := trivial

theorem terms_placeParts (n : ℕ) (l : Fin 8 → Tabs) :
    (placeParts n l).terms = List.ofFn fun k => (placeCoef k, sumLabels (l k)) := by
  have h1 : (Coef.mk false 4 [3]).poly = 2 * (2 * (Polynomial.X - 3)) := by
    simp [Coef.poly]; ring
  have h2 : (Coef.mk false 2 [3]).poly = 2 * (Polynomial.X - 3) := by simp [Coef.poly]
  have h3 : (Coef.mk false 1 [1, 2]).poly = (Polynomial.X - 1) * (Polynomial.X - 2) := by
    simp [Coef.poly]
  have h4 : (Coef.mk true 1 [1, 2]).poly = -((Polynomial.X - 1) * (Polynomial.X - 2)) := by
    simp [Coef.poly]
  have h : (placeParts n l).terms =
      [((Coef.mk false 4 [3]).poly, sumLabels (l 0)), ((Coef.mk false 4 [3]).poly, sumLabels (l 1)),
       ((Coef.mk false 2 [3]).poly, sumLabels (l 2)), ((Coef.mk false 2 [3]).poly, sumLabels (l 3)),
       ((Coef.mk false 4 [3]).poly, sumLabels (l 4)),
       ((Coef.mk false 1 [1, 2]).poly, sumLabels (l 5)),
       ((Coef.mk true 1 [1, 2]).poly, sumLabels (l 6)),
       ((Coef.mk true 1 [1, 2]).poly, sumLabels (l 7))] := rfl
  rw [h, h1, h2, h3, h4]
  rfl

/-- **A successful check for each group gives the merged lists.** The group `g` has the family
`(l.get g).1`, the packed target `(l.get g).2` and the lists `lists k g`. -/
theorem mergedLists {o : ℕ → ℕ → ℕ} (ho : ∀ f, Set.InjOn (o f) {κ | κ < 16 ^ 14})
    {l : List (ℕ × Tab)}
    {lists : Fin 8 → Fin l.length → Tabs} {n u : ℕ}
    (hf : ∀ g k, lists k g = .nil ∨ (l.get g).1 = famC (placeFam k))
    (h : ∀ g, checkParts (o (l.get g).1) (placeParts n fun k => lists k g) u
      (l.get g).2 = true) :
    MergedLists Finset.univ (fun g => (l.get g).1) (fun k => famC (placeFam k)) placeCoef
      (fun k g => sumLabels (lists k g)) u fun g => labels (l.get g).2 where
  fam_eq g _ k := (hf g k).imp (fun h => by rw [h]; rfl) id
  eq g _ := by
    rw [← combine_ofFn, ← terms_placeParts n, checkParts_eq (ho _) (placeParts_ok _ _) (h g),
      scale_eq, back_eq]

/-- **The eight diagrams and the two counterterms** are the value of the packed target. -/
theorem bareU_re_packed {o : ℕ → ℕ → ℕ} (ho : ∀ f, Set.InjOn (o f) {κ | κ < 16 ^ 14})
    {l : List (ℕ × Tab)}
    {lists : Fin 8 → Fin l.length → Tabs} {n u : ℕ} {d : ℝ} (hd : d ∈ Dims)
    (hf : ∀ g k, lists k g = .nil ∨ (l.get g).1 = famC (placeFam k))
    (h : ∀ g, checkParts (o (l.get g).1) (placeParts n fun k => lists k g) u
      (l.get g).2 = true)
    (hL : ∀ g k, ∀ κ ∈ (sumLabels (lists k g)).support, κ < 16 ^ 14 ∧ Under (placeTop k) κ)
    (hp : ∀ k, IsPlace k d (∑ g, sumLabels (lists k g))) :
    (bareU d 1).re = factor * u / (2 * (d - 3)) *
      (QED.Algebra.RowCert.sideVal (LoopB.Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4)
        (packTarget l)).re := by
  have h3 : d ≠ 3 := by have := hd.1; intro h; linarith
  rw [bareU_eq_bareAt one_pos hd, bareAt_eq h3 (mergedLists ho hf h) (fun g _ => hL g) hp,
    Complex.re_ofReal_mul, sideVal_packTarget]

end QED.FourLoop.LoopC

end

end
