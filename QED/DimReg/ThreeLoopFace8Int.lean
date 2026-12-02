/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Conv

/-!
# The boundary integral of the eight-variable line family

Expanding the derivative in the last coordinate and restricting each polynomial
to that face gives the shifted labels in `Iline8`. The Pochhammer factors in
its coefficients convert each shifted Gamma prefactor to the common one.
-/

@[expose] public section

open Complex Filter Set MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt eventually_list poch inv_Gamma_eq_poch)

namespace QED.DimReg.ThreeLoop

/-- The nine-variable Gamma prefactor with the Gamma for the last exponent removed. -/
noncomputable def pfLast8 (m : Fin 8 → ℤ) (d₀ l a : ℂ) : ℂ :=
  Gamma (lineD h8 d₀ l / 2) *
    (Gamma (2 * lineD h8 d₀ l - ∑ b : Fin 8, lineNu w8 m l b - a))⁻¹ *
    ∏ b : Fin 8, (Gamma (lineNu w8 m l b))⁻¹

theorem normLP_snoc8 (m : Fin 8 → ℤ) (d₀ l a : ℂ) :
    normLP (Fin.snoc (lineNu w8 m l) a) (lineD h8 d₀ l) =
      pfLast8 m d₀ l a * (Gamma a)⁻¹ := by
  rw [normLP, pfLast8, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [sub_add_eq_sub_sub]
  ring

private theorem lineNu_lbl8 (n : Fin 9 → ℤ) (β : List ℕ) (l : ℂ) (b : Fin 8) :
    lineNu w8 (lbl8 n β) l b = lineNu w8 (lbl8 n []) l b + β.getD b 0 := by
  simp only [lineNu, lbl8, List.getD_nil, Int.cast_add, Int.cast_natCast]
  ring

private theorem lineD_shift8 (d₀ l : ℂ) (j : ℕ) :
    lineD h8 (d₀ + 2 * j) l = lineD h8 d₀ l + 2 * j := by unfold lineD; ring

private theorem coef8_mul_normF (n : Fin 9 → ℤ) {d₀ l : ℂ}
    (hre : 0 < (lineD h8 d₀ l / 2).re) (j : ℕ) (β : List ℕ) (c : ℤ)
    (hβ : β.length ≤ 8) (hdeg : β.sum + ord8 n ≤ 4 * j) :
    coef8 n d₀ j β c l * F8.normF (lbl8 n β) (d₀ + 2 * j) l =
      (-1) ^ ord8 n * c * fallC (-(lineD h8 d₀ l / 2)) j *
        pfLast8 (lbl8 n []) d₀ l (-(ord8 n : ℂ)) := by
  set ν : Fin 8 → ℂ := lineNu w8 (lbl8 n []) l with hν
  set d : ℂ := lineD h8 d₀ l with hd
  set K : ℕ := ord8 n with hK
  set z : ℂ := 2 * d - ∑ b : Fin 8, ν b + K with hz
  have hm : ((4 * j - β.sum - K : ℕ) : ℂ) = 4 * j - β.sum - K := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsβ : ∑ b : Fin 8, ((β.getD b 0 : ℕ) : ℂ) = β.sum := by
    rw [← Nat.cast_sum, sum_getD_fin 8 β hβ]
  have hGam : Gamma (lineD h8 (d₀ + 2 * j) l / 2) = poch (d / 2) j * Gamma (d / 2) := by
    rw [lineD_shift8, show (d + 2 * j) / 2 = d / 2 + j by ring, Gamma_add_nat_eq hre]
  have hz' : ((4 : ℕ) : ℂ) * lineD h8 (d₀ + 2 * j) l / 2 -
      ∑ b, lineNu w8 (lbl8 n β) l b = z + ((4 * j - β.sum - K : ℕ) : ℂ) := by
    rw [lineD_shift8, hm]
    simp only [lineNu_lbl8 n β l, Finset.sum_add_distrib, hsβ, hz]
    push_cast
    ring
  have hprod : (∏ b : Fin 8, poch (ν b) (β.getD b 0)) *
      ∏ b : Fin 8, (Gamma (lineNu w8 (lbl8 n β) l b))⁻¹ = ∏ b : Fin 8, (Gamma (ν b))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [lineNu_lbl8, inv_Gamma_eq_poch (ν b) (β.getD b 0)]
  have hzp := inv_Gamma_eq_poch z (4 * j - β.sum - K)
  unfold coef8 LineFamily.normF
  rw [F8_h, F8_w, F8_Lp, hGam, hz', fallC_neg, pfLast8, sub_neg_eq_add]
  simp only [← hν, ← hd, ← hK]
  rw [← hz]
  calc
    _ = (-1) ^ (K + j) * c * poch (d / 2) j * Gamma (d / 2) *
        (poch z (4 * j - β.sum - K) * (Gamma (z + ((4 * j - β.sum - K : ℕ) : ℂ)))⁻¹) *
        ((∏ b : Fin 8, poch (ν b) (β.getD b 0)) *
          ∏ b : Fin 8, (Gamma (lineNu w8 (lbl8 n β) l b))⁻¹) := by ring
    _ = _ := by rw [← hzp, hprod, pow_add]; ring

private theorem mem_terms8 {n : Fin 9 → ℤ} {t : ℕ × (List ℕ × ℤ)} (ht : t ∈ terms8 n) :
    t.2.1.length ≤ 8 ∧ (t.2.2 ≠ 0 → t.2.1.sum + ord8 n ≤ 4 * t.1) := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
  refine ⟨List.length_take_le _ _, fun h0 => ?_⟩
  have hdeg : DegOk (ord8 n) (aPolys8 (ord8 n)) := by
    simpa [aPolys, aPolys8] using aPolys_deg 0 (ord8 n)
  have := hdeg j u (List.mem_filter.mp hu).1 h0
  have := sum_take_le u.1 8
  simp only at *
  omega

private theorem length_aPolys8 (k : ℕ) : (aPolys8 k).length = k + 1 := by
  simpa [aPolys, aPolys8] using length_aPolys 0 k

private theorem lpIntegrand_term8 (n : Fin 9 → ℤ) (d₀ l : ℂ) (j : ℕ) (β : List ℕ)
    {x : Fin 8 → ℝ} (hx : x ∈ posOrthant 8) :
    lpIntegrand (fun x => F8.S.G.eval x) (lineNu F8.w (lbl8 n β) l) (lineD F8.h (d₀ + 2 * j) l) x =
      (mono β x : ℂ) * ((∏ b, (x b : ℂ) ^ (lineNu w8 (lbl8 n []) l b - 1)) *
        ((g8.eval x : ℝ) : ℂ) ^ (-(lineD h8 d₀ l / 2) - j)) := by
  have hnu : lineNu F8.w (lbl8 n β) l =
      natShift (lineNu w8 (lbl8 n []) l) fun b => β.getD b 0 := by
    funext b
    rw [natShift, F8_w, lineNu_lbl8]
  rw [hnu, lpIntegrand_natShift _ _ _ _ hx, F8_G, F8_h, lineD_shift8]
  simp only [lpIntegrand, monoEval]
  congr 3
  ring

/-- The last exponent equal to one contributes a weight of one in the last coordinate. -/
theorem wt9_snoc_one8 (ν : Fin 8 → ℂ) (x : Fin 9 → ℝ) :
    wt9 (Fin.snoc ν 1) x = ∏ b, ((Fin.init x b : ℝ) : ℂ) ^ (ν b - 1) := by
  rw [wt9, Fin.prod_univ_castSucc]
  simp [Fin.init]

private theorem map_sum_eval8 (Q : ZPoly) (a B : ℂ) (x : Fin 8 → ℝ) :
    (Q.map fun s => a * s.2 * ((mono s.1 x : ℂ) * B)).sum = a * (ZPoly.eval Q x : ℂ) * B := by
  induction Q with
  | nil => simp
  | cons s Q ih =>
    simp only [List.map_cons, List.sum_cons, ih, ZPoly.eval_cons]
    push_cast
    ring

/-- The normalized boundary integral on the line at large real line parameter. -/
theorem eventually_Iline8_eq (n : Fin 9 → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, Iline8 n d₀ l = (-1) ^ ord8 n * pfLast8 (lbl8 n []) d₀ l (-(ord8 n : ℂ)) *
      ∫ x in posOrthant 8, wt9 (Fin.snoc (lineNu w8 (lbl8 n []) l) 1) (Fin.snoc x 0) *
        faceDeriv (aPolys8 (ord8 n)) (lineD h8 d₀ l) (Fin.snoc x 0) := by
  filter_upwards [eventually_list (terms8 n) fun t =>
      F8.eventually_Jline_eq (lbl8 n t.2.1) (d₀ + 2 * t.1), eventually_re_gt |d₀.re|]
    with l hJ hl
  have hre : 0 < (lineD h8 d₀ l / 2).re := by
    have := neg_abs_le d₀.re
    have := abs_nonneg d₀.re
    norm_num [lineD, h8, div_ofNat_re, add_re, mul_re]
    linarith
  set K := ord8 n
  set A := aPolys8 K
  set f : ℕ × (List ℕ × ℤ) → (Fin 8 → ℝ) → ℂ := fun t x =>
    fallC (-(lineD h8 d₀ l / 2)) t.1 * t.2.2 *
    lpIntegrand (fun x => F8.S.G.eval x) (lineNu F8.w (lbl8 n t.2.1) l)
      (lineD F8.h (d₀ + 2 * t.1) l) x
  have hint : ∀ t ∈ terms8 n, IntegrableOn (f t) (posOrthant 8) :=
    fun t ht => (hJ t ht).1.const_mul _
  have hterm : ∀ t ∈ terms8 n, coef8 n d₀ t.1 t.2.1 t.2.2 l * F8.Iline (lbl8 n t.2.1)
      (d₀ + 2 * t.1) l = (-1) ^ K * pfLast8 (lbl8 n []) d₀ l (-(K : ℂ)) *
        ∫ x in posOrthant 8, f t x := by
    intro t ht
    obtain ⟨hβ, hdeg⟩ := mem_terms8 ht
    rw [LineFamily.Iline, ← mul_assoc, ← (hJ t ht).2, lpIntegral]
    simp only [f]
    rw [integral_const_mul]
    rcases eq_or_ne t.2.2 0 with h0 | h0
    · simp [coef8, h0]
    · rw [coef8_mul_normF n hre t.1 t.2.1 t.2.2 hβ (hdeg h0)]
      ring
  unfold Iline8
  rw [List.map_congr_left hterm, list_sum_map_mul_left, ← integral_list_sum _ hint]
  congr 1
  refine setIntegral_congr_fun (measurableSet_posOrthant 8) fun x hx => ?_
  simp only [f, lpIntegrand_term8 n d₀ l _ _ hx, wt9_snoc_one8, Fin.init_snoc]
  rw [faceDeriv, lpPoly_eval_snoc_zero8, length_aPolys8, ← sum_range_list,
    ← list_sum_map_mul_left]
  simp only [terms8, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp_apply, List.map_map, Function.comp_def]
  rw [map_sum_eval8, show ZPoly.eval (faceZ8 (A.getD j [])) x =
    ZPoly.eval (A.getD j []) (Fin.snoc x 0) from eval_faceZ8_aux _ _]
  ring

end QED.DimReg.ThreeLoop
