/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.TableFamily
public import QED.FourLoop.LoopC.Mirror

/-!
# The combination of values of the group IV(c) as one list of labels

* `placeFam`, `placeTerm`, `placeTop`: the eight traces with their families and their largest
  powers: five places of the inner photon, the line without inner photon, and two mass insertions;
* `IsPlace`: **the hypothesis for one trace**, an equality of polynomials in the fourteen variables
  between the products of the trace and a list of labels;
* `placeCoef`: the coefficients of the eight lists;
* `bareAt_eq`, `bareAt_re`: **the combination `bareAt d 1` is the value of merged lists**, in the
  form that the certificate of the reduction reads;
* `bareU_re`: the same for the combination `bareU d 1` of the eight diagrams on the union of the
  lines.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Table
open QED.Algebra.RowCert
open QED.FourLoop.SetThree.Num (Dims)
open MvPolynomial (C X)

namespace QED.FourLoop.LoopC

/-! ### The eight traces -/

/-- The family of a trace: `0, 1, 2` for the families `5, 6, 7`. -/
def placeFam : Fin 8 → Fin 3 := ![0, 1, 2, 0, 2, 1, 1, 1]

/-- The open line of a trace: five places of the inner photon, the line without inner photon with
the line `p + r`, and the two mass insertions. -/
def placeTerm : Fin 8 → Term := ![chord rF 1, chord rF 0, chord rF 4, chord rF 2, chord rF 3,
  treeTerm [6], ⟨1, [ix 0, el k₁, el k₁, ix 1, el k₃, ix 2], [4, 4, 5, 6]⟩,
  ⟨1, [ix 0, el k₁, ix 1, el k₃, el k₃, ix 2], [4, 5, 5, 6]⟩]

/-- The largest powers of the fourteen variables in the products of a trace. The lines `8, 9, 10`
are those of the closed loop. -/
def placeTop : Fin 8 → Fin 14 → ℕ := ![
  ![1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 0, 0], ![1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 0, 0],
  ![1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 0, 0], ![1, 1, 1, 1, 2, 1, 1, 0, 3, 3, 3, 0, 0, 0],
  ![1, 1, 1, 1, 2, 1, 0, 1, 3, 3, 3, 0, 0, 0], ![1, 1, 1, 0, 1, 0, 1, 1, 3, 3, 3, 0, 0, 0],
  ![1, 1, 1, 0, 1, 0, 2, 1, 3, 3, 3, 0, 0, 0], ![1, 1, 1, 0, 1, 0, 1, 2, 3, 3, 3, 0, 0, 0]]

/-- The powers of the lines of a product in a family. -/
def powersF (F : Fin 3) (τ : List (Factor Mom) × Term) (h : Fin 14) : ℕ :=
  (τ.2.den.map fun a => (renumber F).getD a 14).count h.val

theorem powersF_le : ∀ k : Fin 8, ∀ τ ∈ full lF [placeTerm k], ∀ h : Fin 14,
    powersF (placeFam k) τ h ≤ placeTop k h := by decide +kernel

/-- **A list of labels for the trace `k`** in the dimension `d`: the sum of its products, each
multiplied by the powers of the lines that are missing, is the polynomial of the list. -/
def IsPlace (k : Fin 8) (d : ℝ) (L : ℕ →₀ Polynomial ℤ) : Prop :=
  ((full lF [placeTerm k]).map fun τ => missing (placeTop k) (powersF (placeFam k) τ) *
    numer (C d) (C 1) (gramF (placeFam k) 1 X) τ).sum = listPoly d (placeTop k) L

/-- The number of a family among the eight families. -/
def famC (F : Fin 3) : Fin 8 := ![5, 6, 7] F

theorem valueF_eq (F : Fin 3) (d : ℝ) (τ : List (Factor Mom) × Term) : valueF F d 1 τ =
    (famForm (famC F)).polyVal Link.lines d (-1) (fun h => (powersF F τ h : ℤ))
      (numer (C d) (C 1) (gramF F 1 X) τ) := by
  rw [valueF, one_pow]
  fin_cases F <;> rfl

/-- **The values of the products of a trace are the value of its list.** -/
theorem sum_place {k : Fin 8} {d : ℝ} {L : ℕ →₀ Polynomial ℤ} (h : IsPlace k d L)
    (hL : ∀ κ ∈ L.support, κ < 16 ^ 14 ∧ Under (placeTop k) κ) :
    ((full lF [placeTerm k]).map (valueF (placeFam k) d 1)).sum =
      total (labVal d (famC (placeFam k))) d L := by
  rw [← sum_polyVal (famC (placeFam k)) d _ (powersF_le k) hL h]
  congr 1
  exact List.map_congr_left fun τ _ => valueF_eq _ d τ

/-! ### The combination -/

/-- The coefficients of the eight lists: `2 (d - 3)` with the weights `2, 2, 1, 1, 2` of the places,
and `± (d - 1) (d - 2)` for the counterterms. -/
noncomputable def placeCoef : Fin 8 → Polynomial ℤ :=
  let a := 2 * (Polynomial.X - 3)
  let b := (Polynomial.X - 1) * (Polynomial.X - 2)
  ![2 * a, 2 * a, a, a, 2 * a, b, -b, -b]

/-- The two mass insertions separately. -/
theorem sum_mass (f : List (Factor Mom) × Term → ℂ) :
    ((full lF (massTerms [6])).map f).sum =
      ((full lF [placeTerm 6]).map f).sum + ((full lF [placeTerm 7]).map f).sum := by
  have h : massTerms [6] = [placeTerm 6, placeTerm 7] := rfl
  rw [h]
  simp only [full, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  induction loops lF with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    ring

/-- The combination of values with one coefficient for each trace. -/
theorem bareAt_sum {d : ℝ} (hd : d ≠ 3) : bareAt d 1 = (factor / (2 * (d - 3)) : ℝ) *
    ∑ k : Fin 8, (placeCoef k).aeval (d : ℂ) *
      ((full lF [placeTerm k]).map (valueF (placeFam k) d 1)).sum := by
  have h3 : (d : ℂ) - 3 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hd
  rw [bareAt]
  simp only [sum_mass, Fin.sum_univ_eight]
  simp only [placeCoef, placeFam, Matrix.cons_val, map_mul, map_neg, map_sub, Polynomial.aeval_X,
    map_ofNat, map_one, shellCoef]
  simp only [placeTerm, Matrix.cons_val]
  push_cast
  field_simp
  ring

section Merge

variable {ι : Type*} {s : Finset ι} {fam : ι → ℕ} {lists : Fin 8 → ι → ℕ →₀ Polynomial ℤ}
  {goal : ι → ℕ →₀ Polynomial ℤ} {d : ℝ} {u : ℕ}

/-- **The combination of values is the value of the merged lists.** -/
theorem bareAt_eq (hd : d ≠ 3)
    (H : MergedLists s fam (fun k => famC (placeFam k)) placeCoef lists u goal)
    (hL : ∀ g ∈ s, ∀ k, ∀ κ ∈ (lists k g).support, κ < 16 ^ 14 ∧ Under (placeTop k) κ)
    (h : ∀ k, IsPlace k d (∑ g ∈ s, lists k g)) :
    bareAt d 1 = (factor * u / (2 * (d - 3)) : ℝ) *
      ∑ g ∈ s, total (labVal d (fam g)) ((d : ℂ) - 4) (goal g) := by
  have e : ((factor * u / (2 * (d - 3)) : ℝ) : ℂ) = (factor / (2 * (d - 3)) : ℝ) * (u : ℂ) := by
    push_cast
    ring
  rw [bareAt_sum hd, e, mul_assoc, ← total_merged d H]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_place (h k) fun κ hκ => by
    obtain ⟨g, hg, hκ⟩ := mem_support_sum hκ
    exact hL g hg k κ hκ]

end Merge

/-- **The real part of the combination of values** is the value of the target, in the form that the
certificate of the reduction reads. -/
theorem bareAt_re {l : List (ℕ × Side)} {lists : Fin 8 → Fin l.length → ℕ →₀ Polynomial ℤ} {d : ℝ}
    {u : ℕ} (hd : d ≠ 3)
    (H : MergedLists Finset.univ (fun g => (l.get g).1) (fun k => famC (placeFam k))
      placeCoef lists u fun g => labelsOf (l.get g).2)
    (hL : ∀ g k, ∀ κ ∈ (lists k g).support, κ < 16 ^ 14 ∧ Under (placeTop k) κ)
    (h : ∀ k, IsPlace k d (∑ g, lists k g)) :
    (bareAt d 1).re = factor * u / (2 * (d - 3)) *
      (sideVal (Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (target l)).re := by
  rw [bareAt_eq hd H (fun g _ => hL g) h, Complex.re_ofReal_mul, sideVal_target]

/-- **The eight diagrams and the two counterterms** are the value of the target. -/
theorem bareU_re {l : List (ℕ × Side)} {lists : Fin 8 → Fin l.length → ℕ →₀ Polynomial ℤ} {d : ℝ}
    {u : ℕ} (hd : d ∈ Dims)
    (H : MergedLists Finset.univ (fun g => (l.get g).1) (fun k => famC (placeFam k))
      placeCoef lists u fun g => labelsOf (l.get g).2)
    (hL : ∀ g k, ∀ κ ∈ (lists k g).support, κ < 16 ^ 14 ∧ Under (placeTop k) κ)
    (h : ∀ k, IsPlace k d (∑ g, lists k g)) :
    (bareU d 1).re = factor * u / (2 * (d - 3)) *
      (sideVal (Families.prob.packVal 14 d 1) 1 ((d : ℂ) - 4) (target l)).re := by
  have h3 : d ≠ 3 := by have := hd.1; intro h; linarith
  rw [bareU_eq_bareAt one_pos hd, bareAt_re h3 H hL h]

/-- The factor of the target has the limit `factor * u / 2` in four dimensions. -/
theorem tendsto_factor (u : ℝ) : Filter.Tendsto (fun d : ℝ => factor * u / (2 * (d - 3)))
    (nhds 4) (nhds (factor * u / 2)) := by
  have h : ContinuousAt (fun d : ℝ => factor * u / (2 * (d - 3))) 4 :=
    continuousAt_const.div (by fun_prop) (by norm_num)
  have h1 := h.tendsto
  norm_num at h1 ⊢
  exact h1

end QED.FourLoop.LoopC

end
