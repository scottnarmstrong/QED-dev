/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinSlope
public import QED.DimReg.ThreeLoopFace8MellinPolyConv

/-!
# Affine convergence certificates for active faces

A row records a positive face monomial and its integer perturbation
coefficients. The columns preserve total weight and change one active
exponent by one. Their combined size supplies a bound for the contour.
-/

open Complex Filter MeasureTheory Set
open QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (atRe)

@[expose] public section

namespace QED.DimReg.LineCont

variable {N : ℕ}

/-- The active indices of a certificate label. -/
def lineFaceActive (N : ℕ) (n : List ℤ) : List ℕ :=
  (List.range N).filter fun i => decide (0 < n.getD i 0)

/-- Exponent in a selected polynomial term. -/
def lineFaceBasisExp (P : NPoly) (r : ℕ × List ℤ) (i : Fin N) : ℕ :=
  (P.getD r.1 ([], 0)).1.getD i 0

/-- Perturbation coefficient for one row at a coordinate. -/
def lineFaceBasisCoeff (r : ℕ × List ℤ) (i : Fin N) : ℤ := r.2.getD i 0

/-- Each selected row belongs to the active face and uses only active perturbations. -/
def lineFaceBasisRowOk (N : ℕ) (P : NPoly) (a : List ℕ) (r : ℕ × List ℤ) : Bool :=
  decide (r.1 < P.length) &&
  decide (0 < (P.getD r.1 ([], 0)).2) &&
  decide (∀ i : Fin N, i.val ∉ a → lineFaceBasisExp P r i = 0 ∧ lineFaceBasisCoeff r i = 0)

/-- The integral perturbation columns preserve the weight and change a
single coordinate by one, for each active index. -/
def lineFaceBasisOk (N : ℕ) (P : NPoly) (a : List ℕ) (b : List (ℕ × List ℤ)) : Bool :=
  !b.isEmpty && b.all (lineFaceBasisRowOk N P a) &&
  decide (∀ i : Fin N, ((b.map fun r => lineFaceBasisCoeff r i).sum = 0) ∧
    ∀ j : Fin N, (b.map fun r => lineFaceBasisCoeff r i * lineFaceBasisExp P r j).sum =
      if i.val ∈ a ∧ i = j then 1 else 0)

private theorem basisRowsSum {B : List (ℕ × List ℤ)} {R : Type*} [AddCommMonoid R]
    (f : (ℕ × List ℤ) → R) :
    (∑ j : Fin B.length, f (B.get j)) = (B.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ B.get)).sum = _
  rw [← List.map_ofFn]
  congr 2
  exact List.ofFn_getElem

private theorem basisTermMem {P : NPoly} {r : ℕ × List ℤ} (hr : r.1 < P.length) :
    P.getD r.1 ([], 0) ∈ P := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
  exact List.getElem_mem _

private theorem basisMono_le (P : NPoly) (a : List ℕ) {M : ℕ} (f : Fin M ↪ Fin N)
    (hf : ∀ i : Fin N, i.val ∈ a ↔ i ∈ Set.range f)
    (y : Fin N → ℝ) (hy : ∀ i, 0 ≤ y i) {r : ℕ × List ℤ}
    (hr : lineFaceBasisRowOk N P a r = true) :
    (∏ i : Fin M, y (f i) ^ lineFaceBasisExp P r (f i)) ≤ P.eval y := by
  simp only [lineFaceBasisRowOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  let t := P.getD r.1 ([], 0)
  have he : (∏ i : Fin M, y (f i) ^ lineFaceBasisExp P r (f i)) = mono t.1 y := by
    unfold mono
    rw [← Finset.prod_map (f := fun j : Fin N => y j ^ lineFaceBasisExp P r j) (e := f)]
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hna : j.val ∉ a := fun hh => by
      obtain ⟨i, rfl⟩ := (hf j).mp hh
      exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    change y j ^ lineFaceBasisExp P r j = 1
    rw [(hr.2 j hna).1, pow_zero]
  have hc : (1 : ℝ) ≤ t.2 := by
    exact_mod_cast hr.1.2
  rw [he]
  refine (le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => pow_nonneg (hy j) _) hc).trans ?_
  exact List.single_le_sum (fun z hz => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hy j) _))
    _ (List.mem_map.mpr ⟨t, basisTermMem hr.1.1, rfl⟩)

/-- A bound strictly larger than the total size of the perturbation rows. -/
def lineFaceBasisBound (N : ℕ) (B : List (ℕ × List ℤ)) : ℕ :=
  (B.map fun r => ((List.finRange N).map fun i => (lineFaceBasisCoeff r i).natAbs).sum).sum + 1

/-- Dimension slope from the number of polynomial basis terms. -/
def lineFaceBasisDim (N : ℕ) (B : List (ℕ × List ℤ)) : ℕ := lineFaceBasisBound N B * B.length

/-- Coordinate slope from the sum of the exponent vectors of the basis. -/
def lineFaceBasisSlope (P : NPoly) (B : List (ℕ × List ℤ)) (i : Fin N) : ℕ :=
  lineFaceBasisBound N B * (B.map fun r => lineFaceBasisExp P r i).sum

/-- The selected active-face line works for arbitrary exponent offsets. -/
theorem eventually_integrableOn_of_lineFaceBasis
    (P : NPoly) (a : List ℕ) (B : List (ℕ × List ℤ)) (hB : lineFaceBasisOk N P a B = true)
    {M : ℕ} (f : Fin M ↪ Fin N) (hf : ∀ i : Fin N, i.val ∈ a ↔ i ∈ Set.range f)
    (y : (Fin M → ℝ) → Fin N → ℝ) (hy : Measurable y)
    (hyp : ∀ x ∈ posOrthant M, ∀ i, 0 ≤ y x i)
    (hxy : ∀ x i, y x (f i) = x i) (b : Fin M → ℝ) (c : ℝ) :
    ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (b i + (lineFaceBasisSlope P B (f i) : ℝ) * l.re - 1)) *
        P.eval (y x) ^ (-(c + (lineFaceBasisDim N B : ℝ) * l.re))) (posOrthant M) := by
  simp only [lineFaceBasisOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at hB
  have hn : (Finset.univ : Finset (Fin B.length)).Nonempty := by
    have hn' : 0 < B.length := by
      cases B <;> simp_all
    exact ⟨⟨0, hn'⟩, Finset.mem_univ _⟩
  let α (j : Fin B.length) (i : Fin M) := lineFaceBasisExp P (B.get j) (f i)
  let u (j : Fin B.length) (i : Fin M) := lineFaceBasisCoeff (B.get j) (f i)
  have hrow (j : Fin B.length) : lineFaceBasisRowOk N P a (B.get j) = true :=
    hB.1.2 _ (List.get_mem _ _)
  have hsize (j : Fin B.length) : (∑ i, (u j i).natAbs) ≤ lineFaceBasisBound N B := by
    unfold u
    rw [← Finset.sum_map (f := fun i : Fin N => (lineFaceBasisCoeff (B.get j) i).natAbs) (e := f)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
      Nat.zero_le _).trans ?_
    unfold lineFaceBasisBound
    rw [← sum_map_finRange]
    exact (List.le_sum_of_mem (List.mem_map_of_mem (f := fun r =>
      ((List.finRange N).map fun i => (lineFaceBasisCoeff r i).natAbs).sum)
      (List.get_mem B j))).trans (Nat.le_succ _)
  have hzero (i : Fin M) : (∑ j, u j i) = 0 := by
    exact (basisRowsSum _).trans (hB.2 (f i)).1
  have haxis (i k : Fin M) : (∑ j, u j i * (α j k : ℤ)) = if i = k then 1 else 0 := by
    rw [basisRowsSum (fun r => lineFaceBasisCoeff r (f i) * (lineFaceBasisExp P r (f k) : ℤ))]
    have hfi : (f i).val ∈ a := (hf _).mpr ⟨i, rfl⟩
    simpa only [hfi, true_and, f.injective.eq_iff] using (hB.2 (f i)).2 (f k)
  have hb (j : Fin B.length) (x : Fin M → ℝ) (hx : x ∈ posOrthant M) :
      (∏ i, x i ^ α j i) ≤ P.eval (y x) := by
    simpa only [hxy, α] using basisMono_le P a f hf (y x) (hyp x hx) (hrow j)
  have hg : Measurable (fun x => P.eval (y x)) := by
    have hm : Measurable (fun x : Fin N → ℝ => P.eval x) := by
      exact (continuous_npolyEval P).measurable
    exact hm.comp hy
  have H := eventually_integrableOn_of_affine_exponents Finset.univ hn α u (lineFaceBasisBound N B)
    (by unfold lineFaceBasisBound; omega)
    (fun j _ => hsize j) hzero haxis _ hg (fun j _ => hb j) b c
  have hsl (i : Fin M) : (∑ j, α j i) = (B.map fun r => lineFaceBasisExp P r (f i)).sum :=
    basisRowsSum (B := B) (fun r => lineFaceBasisExp P r (f i))
  simpa only [lineFaceBasisSlope, lineFaceBasisDim, Finset.card_univ, Fintype.card_fin, hsl] using H

theorem lineFaceBasisDim_pos {P : NPoly} {a : List ℕ} {B : List (ℕ × List ℤ)}
    (hB : lineFaceBasisOk N P a B = true) : 0 < lineFaceBasisDim N B := by
  apply Nat.mul_pos (by unfold lineFaceBasisBound; omega)
  simp only [lineFaceBasisOk, Bool.and_eq_true, Bool.not_eq_true'] at hB
  have H := hB.1.1
  cases B <;> simp_all

theorem lineFaceBasis_eval_pos {P : NPoly} {a : List ℕ} {B : List (ℕ × List ℤ)}
    (hB : lineFaceBasisOk N P a B = true) {M : ℕ} (g : Fin M ↪ Fin N)
    (hg : ∀ i : Fin N, i.val ∈ a ↔ i ∈ Set.range g) (x : Fin M → ℝ)
    (hx : x ∈ posOrthant M) : 0 < P.eval (mellinZeroExtend g x) := by
  simp only [lineFaceBasisOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hB
  obtain ⟨r, hr⟩ : ∃ r, r ∈ B := by
    cases B <;> simp_all
  have H := hB.1.2 r hr
  simp only [lineFaceBasisRowOk, Bool.and_eq_true, decide_eq_true_eq] at H
  let t := P.getD r.1 ([], 0)
  have ht : t ∈ P := by
    unfold t
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem H.1.1]
    exact List.getElem_mem _
  have hp := mem_posOrthant.mp hx
  have hb := nPoly_mono_le_eval P ht H.1.2
    (mellinZeroExtend_nonneg g (fun i => (hp i).le))
  apply lt_of_lt_of_le _ hb
  unfold mono
  rw [prod_pow_mellinZeroExtend]
  have hf : ∀ i ∉ Set.range g, t.1.getD i 0 = 0 :=
    fun i hi => (H.2 i (mt (hg i).1 hi)).1
  rw [ite_eq_left hf]
  exact Finset.prod_pos fun i _ => pow_pos (hp i) _

end QED.DimReg.LineCont

end
