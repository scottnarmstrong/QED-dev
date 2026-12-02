/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8MellinWord

/-!
# Changing the contour of the shifted eight-dimensional integral

The original contour identifies the normalized endpoint. The same
differentiated integral can then be transported to a contour at which all
inactive indices have Mellin exponent one.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe halfPlane Irr eventuallyEq_nhdsNE_of_atRe
  zero_mem_halfPlane analyticAt_inv_Gamma_comp)

namespace QED.DimReg.ThreeLoop

private theorem analyticAt_mellinSliceFactor8_tail (n : Fin 9 → ℤ) (d : ℂ)
    (u : List (Fin 8)) (v : Fin 8 → ℕ) (h : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun l =>
      (Gamma (2 * lineD h d l - ∑ i, lineNu v (lbl8 n []) l i + ord8 n))⁻¹ *
        ∏ i, (Gamma (mellinShiftIter (lineNu v (lbl8 n []) l) u i))⁻¹) z := by
  refine (analyticAt_inv_Gamma_comp (by unfold lineD lineNu; fun_prop)).mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => analyticAt_inv_Gamma_comp ?_
  unfold mellinShiftIter lineNu
  fun_prop

theorem meromorphicOn_mellinSliceFactor8 (n : Fin 9 → ℤ) (d : ℂ) (u : List (Fin 8))
    (v : Fin 8 → ℕ) (h : ℕ) : MeromorphicOn (mellinSliceFactor8 n d u v h) halfPlane := by
  intro z _
  have hD : MeromorphicAt (fun l => Gamma (lineD h d l / 2)) z :=
    (Meromorphic.Gamma _).comp_analyticAt (by unfold lineD; fun_prop)
  unfold mellinSliceFactor8
  simpa only [mul_assoc] using hD.fun_mul
    (analyticAt_mellinSliceFactor8_tail n d u v h z).meromorphicAt

theorem continuousAt_mellinSliceFactor8 (n : Fin 9 → ℤ) {d : ℂ} (hd : Irr d)
    (u : List (Fin 8)) (v : Fin 8 → ℕ) (h : ℕ) :
    ContinuousAt (mellinSliceFactor8 n d u v h) 0 := by
  have hD : ContinuousAt (fun l => Gamma (lineD h d l / 2)) 0 := by
    refine ((differentiableAt_Gamma _ fun k hk => hd (-2 * k) ?_).continuousAt).comp
      (f := fun z => lineD h d z / 2) (by unfold lineD; fun_prop)
    simp only [lineD, mul_zero, add_zero] at hk
    push_cast
    linear_combination 2 * hk
  unfold mellinSliceFactor8
  simpa only [mul_assoc] using hD.fun_mul
    (analyticAt_mellinSliceFactor8_tail n d u v h 0).continuousAt

/-- The factor at the endpoint depends only on the integer labels and dimension. -/
theorem mellinSliceFactor8_zero (n : Fin 9 → ℤ) (d : ℂ) (u : List (Fin 8))
    (v : Fin 8 → ℕ) (h : ℕ) :
    mellinSliceFactor8 n d u v h 0 =
      Gamma (d / 2) * (Gamma (2 * d - ∑ i, (n (Fin.castSucc i) : ℂ) + ord8 n))⁻¹ *
        ∏ i, (Gamma ((n (Fin.castSucc i) : ℂ) + (u.count i : ℂ)))⁻¹ := by
  simp only [mellinSliceFactor8, lineD, lineNu, mellinShiftIter, lbl8,
    List.getD_nil, Nat.cast_zero, mul_zero, add_zero]

/-- At every contour satisfying the positive shifted convergence bounds, the continued
derivative has the endpoint prescribed by the normalized value `val8`. -/
theorem exists_mellinSliceLine_val8 (n : Fin 9 → ℤ) (hk : ord8 n ≤ 1)
    (u : List (Fin 8)) (hu : ∀ i, 1 ≤ lbl8 n [] i + (u.count i : ℤ))
    {d : ℂ} (hd : Irr d) (v : Fin 8 → ℕ) (h : ℕ)
    (hc : ∀ t ∈ powTerms (lpPoly.toMv (N := 9)) id
        (mellinLastWord8 n ++ u.map Fin.castSucc), ∀ α ∈ t.Q.support, ∀ᶠ l in atRe,
      LPConvergent (fun x => F8.S.G.eval x)
        (lineNu v (fun i => lbl8 n [] i + (u.count i : ℤ) + (α i.castSucc : ℤ)) l)
        (lineD h (d + 2 * t.j) l)) :
    ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧
      val8 n d = (-1) ^ (ord8 n + u.length) * mellinSliceFactor8 n d u v h 0 * J 0 ∧
      ∀ᶠ l in atRe, J l =
        ∫ x in posOrthant 8, mellinWeightIter (mellinShiftIter (lineNu v (lbl8 n []) l) u) x *
          powFamily lpPoly.toMv id (mellinLastWord8 n ++ u.map Fin.castSucc)
            (lineD h d l / 2) (Fin.snoc x 0) := by
  let m (i : Fin 8) := lbl8 n [] i + (u.count i : ℤ)
  let w := mellinLastWord8 n ++ u.map Fin.castSucc
  have he (v' : Fin 8 → ℕ) (l : ℂ) :
      lineNu v' m l = mellinShiftIter (lineNu v' (lbl8 n []) l) u := by
    funext i
    simp only [m, lineNu, Int.cast_add, Int.cast_natCast, mellinShiftIter]
    ring
  obtain ⟨J, hJ, hJC, hJ0, hJF⟩ :=
    F8.exists_mellinSliceLine lpPoly.toMv w Fin.castSuccEmb eval_toMv_slice8 m hu hd v h
      (by simpa only [Fin.coe_castSuccEmb] using hc)
  obtain ⟨J', hJ', hJC', hJ0', hJF'⟩ :=
    F8.exists_mellinSliceLine lpPoly.toMv w Fin.castSuccEmb eval_toMv_slice8 m hu hd w8 h8
      (fun t _ α _ => by
        simpa only [F8_w, F8_h, Fin.coe_castSuccEmb] using
          (F8.eventually_Jline_eq (fun i => m i + (α i.castSucc : ℤ)) (d + 2 * t.j)).mono
            fun _ hl => hl.1)
  have hy : ∀ᶠ l in atRe, Iline8 n d l =
      (-1) ^ (ord8 n + u.length) * mellinSliceFactor8 n d u w8 h8 l * J' l := by
    filter_upwards [eventually_Iline8_eq_mellinSlice n hk d u, hJF'] with l hI hI'
    rw [hI, hI', he]
  have hM : MeromorphicOn
      (fun l => (-1) ^ (ord8 n + u.length) * mellinSliceFactor8 n d u w8 h8 l * J' l)
      halfPlane := fun l hl => ((MeromorphicAt.const _ _).fun_mul
        (meromorphicOn_mellinSliceFactor8 n d u w8 h8 l hl)).fun_mul (hJ' l hl)
  have hC : ContinuousAt
      (fun l => (-1) ^ (ord8 n + u.length) * mellinSliceFactor8 n d u w8 h8 l * J' l) 0 :=
    (continuousAt_const.fun_mul (continuousAt_mellinSliceFactor8 n hd u w8 h8)).fun_mul hJC'
  have hy' := eventuallyEq_nhdsNE_of_atRe (meromorphicOn_Iline8 n d) hM hy zero_mem_halfPlane
  have hz := tendsto_nhds_unique ((tendsto_Iline8 n hd).congr' hy')
    (hC.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨J, hJ, hJC, ?_, ?_⟩
  · rw [hz, hJ0', ← hJ0, mellinSliceFactor8_zero, mellinSliceFactor8_zero]
  · simpa only [he, mellinZeroExtend_castSucc8] using hJF

end QED.DimReg.ThreeLoop
