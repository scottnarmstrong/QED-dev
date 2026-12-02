/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDCertFullFace8Basis
public import QED.DimReg.ThreeLoopFace8MellinSlope

/-!
# Convergence from the checked active-face bases

For any ordering of the active coordinates, the integer perturbations
produce an eventual convergence line. The proof only needs nonnegativity
of the remaining coordinates to obtain the monomial lower bounds.
-/

@[expose] public section

namespace QED.ThreeLoopD.SetDCertFull

open Complex Filter MeasureTheory Set
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (atRe)

private theorem basisRowsSum {B : List (ℕ × List ℤ)} {R : Type*} [AddCommMonoid R]
    (f : (ℕ × List ℤ) → R) :
    (∑ j : Fin B.length, f (B.get j)) = (B.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ B.get)).sum = _
  rw [← List.map_ofFn]
  congr 2
  exact List.ofFn_getElem

private theorem basisTermMem {r : ℕ × List ℤ} (hr : r.1 < lpPolyLit.length) :
    lpPolyLit.getD r.1 ([], 0) ∈ lpPolyLit := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
  exact List.getElem_mem _

private theorem basisMono_le (a : List ℕ) {N : ℕ} (f : Fin N ↪ Fin 9)
    (hf : ∀ i : Fin 9, i.val ∈ a ↔ i ∈ Set.range f)
    (y : Fin 9 → ℝ) (hy : ∀ i, 0 ≤ y i) {r : ℕ × List ℤ}
    (hr : face8BasisRowOk a r = true) :
    (∏ i : Fin N, y (f i) ^ face8BasisExp r (f i)) ≤ lpPolyLit.eval y := by
  simp only [face8BasisRowOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  let t := lpPolyLit.getD r.1 ([], 0)
  have he : (∏ i : Fin N, y (f i) ^ face8BasisExp r (f i)) = mono t.1 y := by
    unfold mono
    rw [← Finset.prod_map (f := fun j : Fin 9 => y j ^ face8BasisExp r j) (e := f)]
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hna : j.val ∉ a := fun hh => by
      obtain ⟨i, rfl⟩ := (hf j).mp hh
      exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    change y j ^ face8BasisExp r j = 1
    rw [(hr.1.2 j hna).1, pow_zero]
  have hc : (1 : ℝ) ≤ t.2 := by
    exact_mod_cast hr.1.1.2
  rw [he]
  refine (le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => pow_nonneg (hy j) _) hc).trans ?_
  exact List.single_le_sum (fun z hz => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hy j) _))
    _ (List.mem_map.mpr ⟨t, basisTermMem hr.1.1.1, rfl⟩)

/-- Dimension slope from the number of polynomial basis terms. -/
def face8BasisDim (B : List (ℕ × List ℤ)) : ℕ := 20 * B.length

/-- Coordinate slope from the sum of the exponent vectors of the basis. -/
def face8BasisSlope (B : List (ℕ × List ℤ)) (i : Fin 9) : ℕ :=
  20 * (B.map fun r => face8BasisExp r i).sum

/-- The selected active-face line works for arbitrary exponent offsets. -/
theorem eventually_integrableOn_of_face8Basis
    (a : List ℕ) (B : List (ℕ × List ℤ)) (hB : face8BasisOk a B = true)
    {N : ℕ} (f : Fin N ↪ Fin 9) (hf : ∀ i : Fin 9, i.val ∈ a ↔ i ∈ Set.range f)
    (y : (Fin N → ℝ) → Fin 9 → ℝ) (hy : Measurable y)
    (hyp : ∀ x ∈ posOrthant N, ∀ i, 0 ≤ y x i)
    (hxy : ∀ x i, y x (f i) = x i) (b : Fin N → ℝ) (c : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (face8BasisSlope B (f i) : ℝ) * l.re - 1)) *
        lpPolyLit.eval (y x) ^ (-(c + (face8BasisDim B : ℝ) * l.re))) (posOrthant N) := by
  simp only [face8BasisOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at hB
  have hn : (Finset.univ : Finset (Fin B.length)).Nonempty := by
    have hn' : 0 < B.length := by
      cases B <;> simp_all
    exact ⟨⟨0, hn'⟩, Finset.mem_univ _⟩
  let α (j : Fin B.length) (i : Fin N) := face8BasisExp (B.get j) (f i)
  let u (j : Fin B.length) (i : Fin N) := face8BasisCoeff (B.get j) (f i)
  have hrow (j : Fin B.length) : face8BasisRowOk a (B.get j) = true :=
    hB.1.2 _ (List.get_mem _ _)
  have hsize (j : Fin B.length) : (∑ i, (u j i).natAbs) ≤ 20 := by
    have hr := hrow j
    simp only [face8BasisRowOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    unfold u
    rw [← Finset.sum_map (f := fun i : Fin 9 => (face8BasisCoeff (B.get j) i).natAbs) (e := f)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Nat.zero_le _).trans hr.2
  have hzero (i : Fin N) : (∑ j, u j i) = 0 := by
    exact (basisRowsSum _).trans (hB.2 (f i)).1
  have haxis (i k : Fin N) : (∑ j, u j i * (α j k : ℤ)) = if i = k then 1 else 0 := by
    rw [basisRowsSum (fun r => face8BasisCoeff r (f i) * (face8BasisExp r (f k) : ℤ))]
    have hfi : (f i).val ∈ a := (hf _).mpr ⟨i, rfl⟩
    simpa only [hfi, true_and, f.injective.eq_iff] using (hB.2 (f i)).2 (f k)
  have hb (j : Fin B.length) (x : Fin N → ℝ) (hx : x ∈ posOrthant N) :
      (∏ i, x i ^ α j i) ≤ lpPolyLit.eval (y x) := by
    simpa only [hxy, α] using basisMono_le a f hf (y x) (hyp x hx) (hrow j)
  have hg : Measurable (fun x => lpPolyLit.eval (y x)) := by
    have hm : Measurable (fun x : Fin 9 → ℝ => lpPolyLit.eval x) := by
      simpa only [← lpPoly_eq_lit] using measurable_lpPoly
    exact hm.comp hy
  have H := eventually_integrableOn_of_affine_exponents Finset.univ hn α u 20 (by decide)
    (fun j _ => hsize j) hzero haxis _ hg (fun j _ => hb j) b c
  have hsl (i : Fin N) : (∑ j, α j i) = (B.map fun r => face8BasisExp r (f i)).sum :=
    basisRowsSum (B := B) (fun r => face8BasisExp r (f i))
  simpa only [face8BasisSlope, face8BasisDim, Finset.card_univ, Fintype.card_fin, hsl] using H

end QED.ThreeLoopD.SetDCertFull
