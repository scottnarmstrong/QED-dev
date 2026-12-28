/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.Products
public import QED.FourLoop.SetFour.InnerArcsPath

/-!
# Group IV(d): the closed loop of the products is the light-by-light tensor

* `boxV_eq`: the word `boxV` of one order is the integrand `arcTerm`, at the momenta `k = -z`;
* `boxV_integral`: the loop momentum integral of twice the sum of `boxV` over the three orders is
  `π²` times the light-by-light tensor, on the path with a part `τ < 1` of the shift. The integral
  converges absolutely.
-/

public section

open Complex MeasureTheory Matrix
open QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.LoopC (Mom ix sl sqAt vecAt wordMat dotC)
open QED.FourLoop.InnerLight

namespace QED.FourLoop.LoopD

variable {m : Fin 5 → Fin 4 → ℂ} {z : Fin 3 → Fin 4 → ℂ} {q : Fin 4 → ℝ}

private theorem vec_ring (h0 : m 0 = -z 0) (h1 : m 1 = -z 1) (h2 : m 2 = -z 2) (h3 : m 3 = castE q)
    (F : Fin 3) (j : Fin 4) : vecAt m (ring F j) = castE q + lineZ F z j := by
  funext μ
  fin_cases F <;> fin_cases j <;>
    simp [vecAt, ring, lineZ, k, l, Fin.sum_univ_five, h0, h1, h2, h3] <;> ring

private theorem mat_ring (h0 : m 0 = -z 0) (h1 : m 1 = -z 1) (h2 : m 2 = -z 2)
    (h3 : m 3 = castE q) (i : ℕ → Fin 4) (F : Fin 3) (j : Fin 4) :
    factorMat gammaE 1 (vecAt m) i (.prop (ring F j)) = numE 1 (castE q + lineZ F z j) := by
  rw [factorMat, vec_ring h0 h1 h2 h3, numE, slashE, ofReal_one]

private theorem mat_ix (i : ℕ → Fin 4) (n : ℕ) :
    factorMat gammaE 1 (vecAt m) i (ix n) = gammaE (i n) := rfl

private theorem mat_corner (h0 : m 0 = -z 0) (h2 : m 2 = -z 2) (i : ℕ → Fin 4) :
    factorMat gammaE 1 (vecAt m) i (corner 0) = -slashE (z 0) ∧
    factorMat gammaE 1 (vecAt m) i (corner 1) = gammaE (i 1) ∧
    factorMat gammaE 1 (vecAt m) i (corner 2) = gammaE (i 2) ∧
    factorMat gammaE 1 (vecAt m) i (corner 3) = -slashE (z 2) := by
  have e0 : vecAt m (k 0) = -z 0 := by
    funext μ
    simp [vecAt, k, Fin.sum_univ_five, h0]
  have e2 : vecAt m (k 2) = -z 2 := by
    funext μ
    simp [vecAt, k, Fin.sum_univ_five, h2]
  have s (v : Fin 4 → ℂ) : ∑ μ, (-v) μ • gammaE μ = -slashE v := by
    simp only [slashE, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  refine ⟨?_, rfl, rfl, ?_⟩
  · change ∑ μ, vecAt m (k 0) μ • gammaE μ = _
    rw [e0, s]
  · change ∑ μ, vecAt m (k 2) μ • gammaE μ = _
    rw [e2, s]

private theorem line_ring (h0 : m 0 = -z 0) (h1 : m 1 = -z 1) (h2 : m 2 = -z 2)
    (h3 : m 3 = castE q) (F : Fin 3) (j : Fin 4) :
    lineD F m (ringNo j) = sqC (castE q + lineZ F z j) + 1 := by
  have e : rowU F (ringNo j) = ring F j := by
    fin_cases j <;> rfl
  have n : ¬ringNo j < 4 := by
    fin_cases j <;> decide
  rw [lineD, e, ite_eq_right n, sqAt, vec_ring h0 h1 h2 h3]
  simp only [dotC, sqC, sq]

/-- **The closed loop of one order** at the momenta `k = -z`. -/
theorem boxV_eq (h0 : m 0 = -z 0) (h1 : m 1 = -z 1) (h2 : m 2 = -z 2) (h3 : m 3 = castE q)
    (F : Fin 3) (i : ℕ → Fin 4) : boxV F m i = arcTerm F z (fun j => i j) q := by
  have hr := mat_ring h0 h1 h2 h3 i F
  have hl := line_ring h0 h1 h2 h3 F
  obtain ⟨c0, c1, c2, c3⟩ := mat_corner h0 h2 i
  have hx := mat_ix (m := m) i
  have fr : List.finRange 4 = [0, 1, 2, 3] := by decide
  have term (a b : Fin 4) : termV F m i (boxTerm F a b) = trace ((List.finRange 4).flatMap
      fun j => factorMat gammaE 1 (vecAt m) i (corner (ord F j)) ::
        numE 1 (castE q + lineZ F z j) ::
          ((if j = a then [gammaE (i 0), numE 1 (castE q + lineZ F z j)] else []) ++
            if j = b then [gammaE (i 3), numE 1 (castE q + lineZ F z j)] else [])).prod *
      ((sqC (castE q + lineZ F z 0) + 1)⁻¹ * ((sqC (castE q + lineZ F z 1) + 1)⁻¹ *
        ((sqC (castE q + lineZ F z 2) + 1)⁻¹ * ((sqC (castE q + lineZ F z 3) + 1)⁻¹ *
          ((sqC (castE q + lineZ F z a) + 1)⁻¹ * (sqC (castE q + lineZ F z b) + 1)⁻¹))))) := by
    have hd : ((boxTerm F a b).den.map fun n => (lineD F m n)⁻¹).prod =
        (lineD F m (ringNo 0))⁻¹ * ((lineD F m (ringNo 1))⁻¹ * ((lineD F m (ringNo 2))⁻¹ *
          ((lineD F m (ringNo 3))⁻¹ * ((lineD F m (ringNo a))⁻¹ *
            ((lineD F m (ringNo b))⁻¹ * 1))))) := rfl
    simp only [hl, mul_one] at hd
    rw [termV, hd]
    simp only [boxTerm, Int.cast_one, one_mul, wordMat, List.map_flatMap]
    congr 4
    funext j
    split_ifs <;> simp [hr, hx]
  simp only [boxV, boxes, arcs]
  obtain rfl | rfl | rfl : F = 0 ∨ F = 1 ∨ F = 2 := by fin_cases F <;> simp
  all_goals
    simp [term, fr, ord, c0, c1, c2, c3, arcTerm, arcSum, insertWord, ringWord, lineC, ends, ordT,
      mul_assoc]
    ring

/-- **The loop momentum integral of the closed loop** on the path with a part `τ < 1` of the shift.
The path of the products is the case `τ = 1 / 2`. -/
theorem boxV_integral (a : Fin 3 → Fin 4 → ℝ) (i : ℕ → Fin 4) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1)
    {M : (Fin 4 → ℝ) → Fin 5 → Fin 4 → ℂ}
    (h0 : ∀ q, M q 0 = -constPath (partShift τ a) a 0)
    (h1 : ∀ q, M q 1 = -constPath (partShift τ a) a 1)
    (h2 : ∀ q, M q 2 = -constPath (partShift τ a) a 2) (h3 : ∀ q, M q 3 = castE q) :
    Integrable (fun q => ∑ F : Fin 3, 2 * boxV F (M q) i) ∧
      ∫ q, ∑ F : Fin 3, 2 * boxV F (M q) i =
        (Real.pi : ℂ) ^ 2 * box (photon (constPath (partShift τ a) a)) fun j => i j := by
  obtain ⟨hi, he⟩ := box_path a (fun j => i j) hτ0 hτ
  have e : (fun q => ∑ F : Fin 3, 2 * boxV F (M q) i) =
      boxZ (constPath (partShift τ a) a) fun j => i j := by
    funext q
    simp only [boxV_eq (h0 q) (h1 q) (h2 q) (h3 q), boxZ]
  rw [e]
  exact ⟨hi, he.symm⟩

end QED.FourLoop.LoopD

end
