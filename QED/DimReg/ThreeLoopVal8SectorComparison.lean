/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopVal8MellinActive
public import QED.DimReg.ThreeLoopLine
import QED.DimReg.ThreeLoopVal8ContPoint

/-!
# Comparing an active-sector continuation with val8

Positive slopes of the leaf exponents give a common convergence region
and allow continuation back to the physical point in the intersection
of the sector inequalities.
-/

public section

open Complex Filter Topology MeasureTheory Set
open QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe Irr halfPlane eventually_re_gt exists_open_of_atRe)

namespace QED.DimReg.ThreeLoop

variable {N : ℕ}

private def faceSectorForm (S : LPSectorData N) (T : Finset (Fin N))
    (p : List (Fin N × Fin N)) (k : Fin N) : AffForm :=
  leafForm S.D (flagsOf T) p (S.leafMin T p) k

private theorem faceSectorLeaf_eq (S : LPSectorData N) (T : Finset (Fin N))
    (p : List (Fin N × Fin N)) (k : Fin N) (ν : ℂ → Fin N → ℂ) (d : ℂ → ℂ) (l : ℂ) :
    S.leafS T p ν d l k = (faceSectorForm S T p k).eval (ν l) (d l) := by
  rw [faceSectorForm, ← leafExp_eq_eval_leafForm, flagSet_flagsOf]
  rfl

private def faceSectorNu (w : Fin N → ℕ) (ν : Fin N → ℂ) (l : ℂ) (i : Fin N) : ℂ :=
  ν i + w i * l

private theorem faceSectorNu_diff (w : Fin N → ℕ) (ν : Fin N → ℂ) (i : Fin N) :
    Differentiable ℂ (fun l => faceSectorNu w ν l i) := by unfold faceSectorNu; fun_prop

private theorem faceSector_re (S : LPSectorData N) (T : Finset (Fin N))
    (p : List (Fin N × Fin N)) (k : Fin N) (w : Fin N → ℕ) (h : ℕ)
    (ν : Fin N → ℂ) (d l : ℂ) :
    let f := faceSectorForm S T p k
    (S.leafS T p (faceSectorNu w ν) (lineD h d) l k).re =
      (f.eval ν d).re + (slopeZ w h f : ℝ) * l.re := by
  dsimp only
  rw [faceSectorLeaf_eq]
  have H (f : AffForm) :
      f.eval (faceSectorNu w ν l) (lineD h d l) = f.eval ν d + (slopeZ w h f : ℂ) * l := by
    simp only [AffForm.eval, faceSectorNu, lineD, slopeZ, sum_map_finRange]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    ring
  rw [H]
  simp only [add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]

private theorem faceSector_eventually_reGt (S : LPSectorData N) (w : Fin N → ℕ) (h : ℕ)
    (hS : ∀ T, ∀ p ∈ (S.tree T).paths, ∀ k, 1 ≤ slopeZ w h (faceSectorForm S T p k))
    (ν : Fin N → ℂ) (d : ℂ) : ∀ᶠ l in atRe, S.ReGt (faceSectorNu w ν) (lineD h d) 0 l := by
  unfold LPSectorData.ReGt
  refine eventually_all.mpr fun T => ?_
  let P := (S.tree T).paths
  let ok (p : List (Fin N × Fin N)) (l : ℂ) :=
    ∀ k, 0 < (S.leafS T p (faceSectorNu w ν) (lineD h d) l k).re
  have hP : {p | p ∈ P}.Finite := P.finite_toSet
  refine (eventually_all_finite hP (l := atRe) (p := ok)).2 fun p hp =>
    eventually_all.mpr fun k => ?_
  let f := faceSectorForm S T p k
  filter_upwards [eventually_re_gt |(f.eval ν d).re|] with l hl
  rw [faceSector_re]
  have hZ : (1 : ℝ) ≤ slopeZ w h f := by exact_mod_cast hS T p hp k
  have h₀ := abs_nonneg (f.eval ν d).re
  have h₁ := neg_le_abs (f.eval ν d).re
  have h₂ := mul_le_mul_of_nonneg_right hZ (h₀.trans hl.le)
  change 0 < (f.eval ν d).re + (slopeZ w h f : ℝ) * l.re
  linarith

private theorem faceSector_convex (S : LPSectorData N) (w : Fin N → ℕ) (h K : ℕ)
    (ν : Fin N → ℂ) (d : ℂ) :
    Convex ℝ (halfPlane ∩ {l | S.ReGt (faceSectorNu w ν) (lineD h d) (-K) l}) := by
  refine (convex_halfSpace_re_gt (-1)).inter ?_
  intro x hx y hy a b ha hb hab T ps hps k
  have h₁ := hx T ps hps k
  have h₂ := hy T ps hps k
  rw [faceSector_re] at h₁ h₂ ⊢
  simp only [add_re, smul_re, smul_eq_mul]
  by_cases ha' : a = 0
  · have hb' : b = 1 := by linarith
    simp only [ha', hb', zero_mul, one_mul, zero_add]
    exact h₂
  · have h₃ := mul_lt_mul_of_pos_left h₁ (lt_of_le_of_ne ha (Ne.symm ha'))
    have h₄ := mul_le_mul_of_nonneg_left h₂.le hb
    nlinarith [congrArg (fun r : ℝ => r * (((faceSectorForm S T ps k).eval ν d).re + K)) hab]

/-- At a regular physical point, a certified active sector gives the same
continued value as the full face construction, with its Gamma prefactor. -/
theorem val8_eq_lpCont_active {K₀ : ℕ} (S : LPSectorData N) (w : Fin N → ℕ)
    (h : ℕ) (hh : 0 < h) (g : Fin N ↪ Fin 9) (σ : Fin (N + K₀) ≃ Fin 8)
    (hg : g = mellinActiveEmb K₀ (σ.toEmbedding.trans Fin.castSuccEmb))
    (n : Fin 9 → ℤ) (hn : ∀ i, 0 ≤ n i) (h8 : n 8 = 0)
    (ha : ∀ j, j ∈ range g ↔ 0 < n j)
    (hEq : ∀ x, S.G.eval x = lpPoly.eval (mellinZeroExtend g x))
    (hp : ∀ x ∈ posOrthant N, 0 < S.G.eval x)
    (hlin : ∀ j ∉ range g, ∃ t ∈ lpPoly, 0 < t.2 ∧ t.1.getD j.val 0 = 1 ∧
      ∀ i ∉ range g, i ≠ j → t.1.getD i.val 0 = 0)
    (hS : ∀ T, ∀ p ∈ (S.tree T).paths, ∀ k,
      1 ≤ slopeZ w h (leafForm S.D (flagsOf T) p (S.leafMin T p) k))
    {ν : ℂ → Fin N → ℂ} {d : ℂ → ℂ} {z : ℂ} (K : ℕ)
    (hν : ν z = fun i => (n (g i) : ℂ)) (hd : Irr (d z))
    (hreg : S.ReGt ν d (-K) z)
    (hno : ∀ T, ∀ p ∈ (S.tree T).paths, ∀ i : Fin N, ∀ j : ℕ,
      S.leafS T p ν d z i + j ≠ 0) :
    val8 n (d z) = mellinActiveFactor8 n (d z) * S.lpCont K ν d z := by
  let v : Fin 9 → ℕ := Function.extend g w (fun _ => 0)
  have hv (j : Fin 9) (hj : j ∉ range g) : v j = 0 := Function.extend_apply' _ _ _ hj
  have hg' (i : Fin N) : v (g i) = w i := g.injective.extend_apply _ _ _
  have hs : ∀ T, ∀ p ∈ (S.tree T).paths, ∀ k,
      1 ≤ slopeZ w h (faceSectorForm S T p k) := hS
  have hbase (b : Fin N → ℝ) (s : ℝ) :
      ∀ᶠ l in atRe, IntegrableOn
        (fun x => (∏ i, x i ^ (b i + (v (g i) : ℝ) * l.re - 1)) *
          lpPoly.eval (mellinZeroExtend g x) ^ (-(s + h * l.re))) (posOrthant N) := by
    have hm : Measurable (fun x : Fin N → ℝ => S.G.eval x) :=
      (continuous_npolyEval _).measurable
    filter_upwards [faceSector_eventually_reGt S w h hs (fun i => (b i : ℂ)) (2 * (s : ℂ))]
      with l hl
    have hI := S.lpConvergent_of_re (differentiable_lineD h _) hl
    rw [lpConvergent_iff_re hm hp] at hI
    rw [show (lineD h (2 * (s : ℂ)) l).re / 2 = s + h * l.re by
      norm_num [lineD, add_re, mul_re]
      ring] at hI
    simpa only [faceSectorNu, add_re, mul_re, natCast_re, natCast_im, ofReal_re, zero_mul,
      sub_zero, hEq, hg'] using hI
  have hnon (i : Fin 9) : n i ≠ -1 := by have H := hn i; omega
  obtain ⟨J, hMer, hJ, hVal, hFar⟩ :=
    exists_mellinActiveLine_val8 σ n none (by intro i; have := hn i; omega)
      (by intro i; simp [hnon i]) h8.le hd v h hh g hg ha
      (fun x hx => hEq x ▸ hp x hx) hlin hv hbase
  let ν' := faceSectorNu w (ν z)
  let d' := lineD h (d z)
  let U := halfPlane ∩ {l | S.ReGt ν' d' (-K) l}
  let C := S.lpCont K ν' d'
  have hν' : ν' 0 = ν z := by funext i; simp [ν', faceSectorNu]
  have hd' : d' 0 = d z := by simp [d', lineD]
  have he (T : Finset (Fin N)) (ps : List (Fin N × Fin N)) (k : Fin N) :
      S.leafS T ps ν' d' 0 k = S.leafS T ps ν d z k := by
    rw [faceSectorLeaf_eq, faceSectorLeaf_eq, hν', hd']
  have hu : (0 : ℂ) ∈ U := by
    refine ⟨TwoLoopSESector.zero_mem_halfPlane, ?_⟩
    intro T ps hp' k
    rw [he]
    exact hreg T ps hp' k
  have hMer' : MeromorphicOn C U := fun l hl =>
    S.meromorphicAt_lpCont K (faceSectorNu_diff _ _) (differentiable_lineD _ _) hl.2
  have hC : ContinuousAt C 0 := by
    refine (S.analyticAt_lpCont K (faceSectorNu_diff _ _) (differentiable_lineD _ _)
      hu.2 fun T ps hp' k j => ?_).continuousAt
    rw [he]
    exact hno T ps hp' k j
  have hBoth :
      ∀ᶠ l in atRe, S.ReGt ν' d' 0 l ∧ J l = C l := by
    filter_upwards [hFar, faceSector_eventually_reGt S w h hs (ν z) (d z)] with l hL hR
    have hnu : lineNu (v ∘ g) (n ∘ g) l = ν' l := by
      funext i
      simp only [lineNu, Function.comp_apply, hg', ν', faceSectorNu, hν]
    refine ⟨hR, ?_⟩
    rw [hL, hnu]
    unfold C d' ν'
    rw [← S.lpIntegral_eq_lpCont K (differentiable_lineD h (d z)) hR]
    simp only [Option.toList_none, powFamily_nil, NPoly.eval_toMv, id, lpIntegral,
      lpIntegrand, mellinWeightIter, hEq]
  obtain ⟨V, hVo, hVne, hVU, heq⟩ := exists_open_of_atRe hBoth
  have hev : J =ᶠ[𝓝[≠] (0 : ℂ)] C :=
    eventuallyEq_nhdsNE_of_meromorphicOn (fun l (hl : l ∈ U) => hMer l hl.1) hMer'
      (faceSector_convex S w h K (ν z) (d z)).isPreconnected
      (fun l hl => ⟨hVU hl, fun T ps hp' i =>
        lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg K)) ((heq l hl).1 T ps hp' i)⟩)
      hVo hVne (fun l hl => (heq l hl).2) hu
  have hJ0 := tendsto_nhds_unique
    ((hJ.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    (hC.tendsto.mono_left nhdsWithin_le_nhds)
  have h0 := S.lpCont_congr_value K hν' hd'
  rw [hVal, hJ0]
  simp only [Option.toList_none, List.length_nil, pow_zero, one_mul]
  exact congrArg (fun u => mellinActiveFactor8 n (d z) * u) h0

end QED.DimReg.ThreeLoop
