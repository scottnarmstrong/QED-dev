/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.LinkMatrix
public import QED.FourLoop.LoopC.LinkReal

/-!
# Group IV(c): the renormalized open line at real momenta

The lines of the words carry `p + k`, those of `radLine` carry `p - k`. With the opposite signs of
all momenta `radLine` is an integral over the inner photon `r` of values `openVal`:

* `chords_openVal`: the eight places of the inner photon at one momentum `r`;
* `radLine_eq`: the line with its two counterterms, as one integral over `r`.
-/

@[expose] public section

open Matrix MeasureTheory Complex
open QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.OpenPhoton
open QED.FourLoop.QuenchedLoop (massOne)

namespace QED.FourLoop.LoopC

/-! ### The lines at real momenta -/

section Lines

variable (M : ℂ) (q₁ q₃ l r : Fin 4 → ℂ)

theorem vecAt_moms (v : Mom) : vecAt (moms q₁ q₃ l r) v = fun μ =>
    v 0 * q₁ μ + v 1 * q₃ μ + v 2 * l μ + v 3 * r μ + v 4 * restE 1 μ := by
  funext μ
  simp [vecAt, moms, Fin.sum_univ_five]

/-- The electron line `(p + w)² + 1`. -/
noncomputable def shellAt (w : Fin 4 → ℂ) : ℂ := dotC w w - 2 * I * w 0

theorem dotC_rest (w : Fin 4 → ℂ) :
    dotC (fun μ => w μ + restE 1 μ) (fun μ => w μ + restE 1 μ) + 1 = shellAt w := by
  simp [dotC, shellAt, Fin.sum_univ_four, restE]
  linear_combination I_sq

theorem lineVal_four : lineVal M (moms q₁ q₃ l r) 4 = shellAt q₁ := by
  rw [← dotC_rest]; simp [lineVal, sqAt, vecAt_moms, ext, k₁]

theorem lineVal_five : lineVal M (moms q₁ q₃ l r) 5 = shellAt q₃ := by
  rw [← dotC_rest]; simp [lineVal, sqAt, vecAt_moms, ext, k₃]

theorem lineVal_six : lineVal M (moms q₁ q₃ l r) 6 = shellAt r := by
  rw [← dotC_rest]; simp [lineVal, sqAt, vecAt_moms, ext, rU]

theorem lineVal_seven : lineVal M (moms q₁ q₃ l r) 7 = shellAt (q₁ + r) := by
  rw [← dotC_rest]; simp [lineVal, sqAt, vecAt_moms, ext, k₁, rU]

theorem lineVal_eight : lineVal M (moms q₁ q₃ l r) 8 = shellAt (q₃ + r) := by
  rw [← dotC_rest]; simp [lineVal, sqAt, vecAt_moms, ext, k₃, rU]

theorem lineVal_three : lineVal M (moms q₁ q₃ l r) 3 = dotC r r := by
  simp [lineVal, sqAt, vecAt_moms, rU]

/-- The numerator of the electron with the momentum `p + v`. -/
theorem factorMat_el (i : ℕ → Fin 4) (v : Mom) (w : Fin 4 → ℂ)
    (h : vecAt (moms q₁ q₃ l r) (ext + v) = fun μ => w μ + restE 1 μ) :
    factorMat gammaE 1 (vecAt (moms q₁ q₃ l r)) i (el v) = numE 1 (restE 1 + w) := by
  rw [el, factorMat, h, numE, slashE]
  simp only [Pi.add_apply, add_comm (w _), ofReal_one]

theorem factorMat_ix (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) (n : ℕ) :
    factorMat gammaE 1 (vecAt m) i (ix n) = gammaE (i n) := rfl

theorem el_one (i : ℕ → Fin 4) : factorMat gammaE 1 (vecAt (moms q₁ q₃ l r)) i (el k₁) =
    numE 1 (restE 1 + q₁) := factorMat_el _ _ _ _ _ _ _ (by simp [vecAt_moms, ext, k₁])

theorem el_three (i : ℕ → Fin 4) : factorMat gammaE 1 (vecAt (moms q₁ q₃ l r)) i (el k₃) =
    numE 1 (restE 1 + q₃) := factorMat_el _ _ _ _ _ _ _ (by simp [vecAt_moms, ext, k₃])

theorem el_r (i : ℕ → Fin 4) : factorMat gammaE 1 (vecAt (moms q₁ q₃ l r)) i (el rU) =
    numE 1 (restE 1 + r) := factorMat_el _ _ _ _ _ _ _ (by simp [vecAt_moms, ext, rU])

theorem el_one_r (i : ℕ → Fin 4) :
    factorMat gammaE 1 (vecAt (moms q₁ q₃ l r)) i (el (k₁ + rU)) = numE 1 (restE 1 + (q₁ + r)) :=
  factorMat_el _ _ _ _ _ _ _ (by simp [vecAt_moms, ext, k₁, rU])

theorem el_three_r (i : ℕ → Fin 4) :
    factorMat gammaE 1 (vecAt (moms q₁ q₃ l r)) i (el (k₃ + rU)) = numE 1 (restE 1 + (q₃ + r)) :=
  factorMat_el _ _ _ _ _ _ _ (by simp [vecAt_moms, ext, k₃, rU])

end Lines

/-- The propagator of the electron with the momentum `p + k`. -/
theorem lineProp_neg (k : E4) :
    lineProp (-k) = (shellAt (castE k))⁻¹ • numE 1 (restE 1 + castE k) := by
  have h1 : electronDen 1 (-k) = shellAt (castE k) := by
    simp [electronDen, shellAt, dotC, sqE, castE, sq]
    ring
  have h2 : restE 1 - castE (-k) = restE 1 + castE k := by
    funext μ; simp [castE]
  rw [lineProp, h1, h2]

theorem castE_add' (k l : E4) : castE (k + l) = castE k + castE l := by
  funext μ; simp [castE]

theorem dotC_castE (k : E4) : dotC (castE k) (castE k) = (sqE k : ℂ) := by
  simp [dotC, castE, sqE, sq]

theorem dotC_castE_ne {k : E4} (hk : k ≠ 0) : dotC (castE k) (castE k) ≠ 0 := by
  rw [dotC_castE]
  exact ofReal_ne_zero.2 ((pow_pos (norm_pos_iff.2 hk) 2).trans_le (sq_norm_le_sqE k)).ne'

/-! ### The eight places -/

theorem sum_chords (f : Fin 4 × Fin 4 → ℂ) : ∑ c ∈ chords, f c = f (0, 1) + f (0, 2) + f (0, 3) +
    f (1, 1) + f (1, 2) + f (1, 3) + f (2, 2) + f (2, 3) := by
  have h : chords = {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- **The eight places of the inner photon** with the momentum `r`. -/
theorem chords_openVal (M : ℂ) (q₁ q₃ r : E4) (l : Fin 4 → ℂ) (hr : dotC (castE r) (castE r) ≠ 0)
    (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    ∑ c ∈ chords, ∑ ν, lineWord (dressed (OpenPhoton.segment (-q₁) (-q₃)) (-r) ν c.1 c.2) a u ρ =
      dotC (castE r) (castE r) * ∑ ν, openVal M (moms (castE q₁) (castE q₃) l (castE r))
        (List.ofFn (chord rU)) (idxIn a u ρ ν) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have p1 : lineProp (-q₁ + -r) = (shellAt (castE (q₁ + r)))⁻¹ •
      numE 1 (restE 1 + castE (q₁ + r)) := by rw [← neg_add]; exact lineProp_neg (q₁ + r)
  have p3 : lineProp (-q₃ + -r) = (shellAt (castE (q₃ + r)))⁻¹ •
      numE 1 (restE 1 + castE (q₃ + r)) := by rw [← neg_add]; exact lineProp_neg (q₃ + r)
  have e : idxIn a u ρ ν 0 = a 0 ∧ idxIn a u ρ ν 1 = a 1 ∧ idxIn a u ρ ν 2 = a 2 ∧
      idxIn a u ρ ν 3 = u ∧ idxIn a u ρ ν 4 = ρ ∧ idxIn a u ρ ν 5 = ν :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := e
  rw [sum_chords]
  have e6 : List.ofFn (chord rU) = [chord rU 0, chord rU 1, chord rU 2, chord rU 3, chord rU 4,
    chord rU 5, chord rU 6, chord rU 7] := by simp [List.ofFn_succ]
  rw [openVal, e6]
  simp only [chord, Matrix.cons_val,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil,
    wordMat, factorMat_ix, el_one, el_three, el_r, el_one_r, el_three_r, lineVal_three,
    lineVal_four, lineVal_five, lineVal_six, lineVal_seven, lineVal_eight, e0, e1, e2, e3, e4, e5]
  simp only [lineWord, dressed, bare, OpenPhoton.segment, Matrix.cons_val, Fin.isValue,
    Fin.reduceLT, Fin.reduceEq, or_false, or_true, ite_true, ite_false, or_self, zero_add,
    one_mul, mul_one, p1, p3, lineProp_neg, castE_add', smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_eq_mul, mul_assoc, Int.cast_one, add_zero, lt_self_iff_false]
  refine (mul_inv_cancel_left₀ hr _).symm.trans ?_
  ring

/-! ### The counterterms -/

theorem tree_openVal (M : ℂ) (q₁ q₃ : E4) (l r : Fin 4 → ℂ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    electronLine 1 (-q₁) (-q₃) a u ρ =
      openVal M (moms (castE q₁) (castE q₃) l r) [treeTerm []] (idxAt a u ρ) := by
  rw [electronLine_eq]
  obtain ⟨e0, e1, e2, e3, e4⟩ : idxAt a u ρ 0 = a 0 ∧ idxAt a u ρ 1 = a 1 ∧ idxAt a u ρ 2 = a 2 ∧
      idxAt a u ρ 3 = u ∧ idxAt a u ρ 4 = ρ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [openVal, treeTerm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, wordMat, factorMat_ix, el_one, el_three, lineVal_four,
    lineVal_five, e0, e1, e2, e3, e4, lineProp_neg, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_eq_mul, mul_assoc, mul_one, add_zero, Int.cast_one, one_mul]
  ring

theorem mass_openVal (M : ℂ) (q₁ q₃ : E4) (l r : Fin 4 → ℂ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    massLine (-q₁) (-q₃) a u ρ =
      openVal M (moms (castE q₁) (castE q₃) l r) (massTerms []) (idxAt a u ρ) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ : idxAt a u ρ 0 = a 0 ∧ idxAt a u ρ 1 = a 1 ∧ idxAt a u ρ 2 = a 2 ∧
      idxAt a u ρ 3 = u ∧ idxAt a u ρ 4 = ρ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [massLine_eq]
  simp only [openVal, massTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.prod_cons, List.prod_nil, wordMat, factorMat_ix, el_one, el_three, lineVal_four,
    lineVal_five, e0, e1, e2, e3, e4, Int.cast_one, one_mul, mul_one, add_zero]
  simp only [massPart, lineWord, bare, OpenPhoton.segment, Matrix.cons_val, Fin.isValue,
    Fin.reduceEq, or_false, or_true, ite_true, ite_false, or_self, one_mul, mul_one,
    lineProp_neg, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, mul_assoc]
  ring

/-! ### The integral over the inner photon -/

theorem integral_gauss {s : ℝ} (hs : 0 < s) :
    Integrable (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ)) ∧
      ∫ r : E4, (Real.exp (-(s * sqE r)) : ℂ) = (Real.pi : ℂ) ^ 2 / s ^ 2 := by
  have e (r : E4) : (Real.exp (-(s * sqE r)) : ℂ) = gaussExp s 0 r := by
    simp [gaussExp]
  have h := gaussExp_zero hs 0
  have h1 : ∫ r : E4, (Real.exp (-(s * sqE r)) : ℂ) = (Real.pi : ℂ) ^ 2 / s ^ 2 := by
    simp only [e, h]
    simp [div_pow]
  refine ⟨?_, h1⟩
  by_contra hn
  rw [integral_undef hn] at h1
  exact div_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2 Real.pi_ne_zero))
    (pow_ne_zero 2 (ofReal_ne_zero.2 hs.ne')) h1.symm

/-- The line with an inner photon and its counterterms, for the values of the indices. The
counterterms carry the inverse of the Gaussian integral. -/
noncomputable def lineAll (s : ℝ) (M : ℂ) (m : Fin 5 → Fin 4 → ℂ) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ℂ :=
  lineVal M m 3 * ∑ ν, openVal M m (List.ofFn (chord rU)) (idxIn a u ρ ν) +
    4 * (s : ℂ) ^ 2 * (waveOne s * openVal M m [treeTerm []] (idxAt a u ρ) -
      massOne s * openVal M m (massTerms []) (idxAt a u ρ))

/-- **The renormalized line** as one integral over the inner photon. -/
theorem radLine_eq {s : ℝ} (hs : 0 < s) (M : ℂ) {q₁ q₃ : E4} (h₁ : q₁ ≠ 0) (h₃ : q₃ ≠ 0)
    (l : Fin 4 → ℂ) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Integrable (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ) *
      lineAll s M (moms (castE q₁) (castE q₃) l (castE r)) a u ρ) ∧
    radLine s (-q₁) (-q₃) a u ρ = (4 * (Real.pi : ℂ) ^ 2)⁻¹ * ∫ r : E4,
      (Real.exp (-(s * sqE r)) : ℂ) *
        lineAll s M (moms (castE q₁) (castE q₃) l (castE r)) a u ρ := by
  have ic (c) (hc : c ∈ chords) := (integrable_chord hs (neg_ne_zero.2 h₁) (neg_ne_zero.2 h₃) hc
    a u ρ).comp_neg
  have ne : ∀ᵐ r : E4, r ≠ 0 := by simp [ae_iff, measure_singleton]
  set K := 4 * (s : ℂ) ^ 2 * (waveOne s * electronLine 1 (-q₁) (-q₃) a u ρ -
    massOne s * massLine (-q₁) (-q₃) a u ρ) with hK
  have hn (r : E4) : sqE (-r) = sqE r := by simp [sqE]
  have e : (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ) *
      lineAll s M (moms (castE q₁) (castE q₃) l (castE r)) a u ρ) =ᵐ[volume] fun r =>
        (∑ c ∈ chords, (Real.exp (-(s * sqE (-r))) : ℂ) *
          ∑ ν, lineWord (dressed (OpenPhoton.segment (-q₁) (-q₃)) (-r) ν c.1 c.2) a u ρ) +
        K * (Real.exp (-(s * sqE r)) : ℂ) := by
    filter_upwards [ne] with r hr
    have hd := dotC_castE_ne hr
    rw [← Finset.mul_sum, chords_openVal M q₁ q₃ r l hd, lineAll, lineVal_three,
      ← tree_openVal, ← mass_openVal, hK, hn]
    ring
  have i1 := integrable_finsetSum chords ic
  have i2 := (integral_gauss hs).1.const_mul K
  refine ⟨(i1.add i2).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_add i1 i2, integral_finsetSum _ ic, integral_const_mul,
    (integral_gauss hs).2, radLine]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h2 (c : Fin 4 × Fin 4) : ∫ r : E4, (Real.exp (-(s * sqE (-r))) : ℂ) *
      ∑ ν, lineWord (dressed (OpenPhoton.segment (-q₁) (-q₃)) (-r) ν c.1 c.2) a u ρ =
        4 * (Real.pi : ℂ) ^ 2 * chordLine s c (-q₁) (-q₃) a u ρ := by
    rw [integral_neg_eq_self (fun r : E4 => (Real.exp (-(s * sqE r)) : ℂ) *
      ∑ ν, lineWord (dressed (OpenPhoton.segment (-q₁) (-q₃)) r ν c.1 c.2) a u ρ), chordLine]
    field_simp
  simp only [h2, ← Finset.mul_sum, hK]
  field_simp
  ring

end QED.FourLoop.LoopC

end
