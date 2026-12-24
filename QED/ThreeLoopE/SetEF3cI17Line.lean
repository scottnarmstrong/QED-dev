/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalShared
public import QED.DimReg.ThreeLoopVal8D8UnitPowers
import QED.DimReg.ThreeLoopFace8Convergence
import QED.DimReg.ThreeLoopVal8ContPoint

/-!
# Unit values of f3c from a certified sector decomposition

A line value (`IsLPLineValue`) is continued from the absolutely convergent Lee–Pomeransky integrals
along some line `ν + w λ`, `d + 2 h λ`. If the polynomial has a certified sector decomposition, then
absolute convergence forces every leaf exponent to have positive real part
(`LPSectorData.reGt_of_lpConvergent`), whatever the direction `(w, h)` is. So the line value is the
value of the sector continuation at the end point (`IsLPLineValue.eq_lpCont`), and does not depend
on the direction. For a unit value of `f3c` this is `F3cIsUnitValue.eq_d8UnitVal`.
-/

public section

open Complex Filter Topology MeasureTheory Set QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (atRe halfPlane exists_open_of_atRe zero_mem_halfPlane Irr)

namespace QED.ThreeLoopE

variable {N : ℕ}

private theorem f3cLine_leafS (S : LPSectorData N) (T : Finset (Fin N))
    (p : List (Fin N × Fin N)) (k : Fin N) (ν : ℂ → Fin N → ℂ) (d : ℂ → ℂ) (l : ℂ) :
    S.leafS T p ν d l k = (d8UnitForm S T p k).eval (ν l) (d l) := by
  rw [d8UnitForm, ← leafExp_eq_eval_leafForm, flagSet_flagsOf]
  rfl

private theorem f3cLine_re (S : LPSectorData N) (T : Finset (Fin N)) (p : List (Fin N × Fin N))
    (k : Fin N) (w : Fin N → ℕ) (h : ℕ) (ν : Fin N → ℤ) (d l : ℂ) :
    (S.leafS T p (lineNu w ν) (lineD h d) l k).re =
      baseRe (d8UnitForm S T p k) ν d + slopeZ w h (d8UnitForm S T p k) * l.re := by
  rw [f3cLine_leafS, re_eval_line]

private theorem f3cLine_convex (S : LPSectorData N) (w : Fin N → ℕ) (h K : ℕ)
    (ν : Fin N → ℤ) (d : ℂ) :
    Convex ℝ (halfPlane ∩ {l | S.ReGt (lineNu w ν) (lineD h d) (-K) l}) := by
  refine (convex_halfSpace_re_gt (-1)).inter ?_
  intro x hx y hy a b ha hb hab T ps hps k
  have h₁ := hx T ps hps k
  have h₂ := hy T ps hps k
  rw [f3cLine_re] at h₁ h₂ ⊢
  simp only [add_re, smul_re, smul_eq_mul]
  by_cases ha' : a = 0
  · have hb' : b = 1 := by linarith
    simp only [ha', hb', zero_mul, one_mul, zero_add]
    exact h₂
  · have h₃ := mul_lt_mul_of_pos_left h₁ (lt_of_le_of_ne ha (Ne.symm ha'))
    have h₄ := mul_le_mul_of_nonneg_left h₂.le hb
    nlinarith [congrArg (fun r : ℝ => r * (baseRe (d8UnitForm S T ps k) ν d + K)) hab]

/-- **A line value is the sector continuation**, for any direction `(w, h)` along which the
integrals converge, at a point where the leaf exponents are regular. -/
theorem IsLPLineValue.eq_lpCont (S : LPSectorData N) {P : (Fin N → ℝ) → ℝ}
    (hP : ∀ x, P x = S.G.eval x) (hpos : ∀ x ∈ posOrthant N, 0 < P x)
    {w : Fin N → ℕ} {h : ℕ} {n : Fin N → ℤ} {v : ℂ} {ν : ℂ → Fin N → ℂ} {d : ℂ → ℂ} {z : ℂ}
    (hv : IsLPLineValue P w h n (d z) v)
    (hbase : ∀ (c : Fin N → ℝ) (s : ℝ), ∀ᶠ l in atRe, IntegrableOn
      (fun x => (∏ i, x i ^ (c i + (w i : ℝ) * l.re - 1)) * P x ^ (-(s + h * l.re)))
      (posOrthant N))
    (K : ℕ) (hν : ν z = fun i => (n i : ℂ)) (hreg : S.ReGt ν d (-K) z)
    (hno : ∀ T, ∀ p ∈ (S.tree T).paths, ∀ i : Fin N, ∀ j : ℕ, S.leafS T p ν d z i + j ≠ 0) :
    v = S.lpCont K ν d z := by
  obtain rfl : P = fun x => S.G.eval x := funext hP
  obtain ⟨J, hMer, hJ, rfl, hFar⟩ := hv
  let ν' := lineNu w n
  let d' := lineD h (d z)
  let U := halfPlane ∩ {l | S.ReGt ν' d' (-K) l}
  let C := S.lpCont K ν' d'
  have hd := differentiable_lineD h (d z)
  have hν' : ν' 0 = ν z := by funext i; simp [ν', lineNu, hν]
  have hd' : d' 0 = d z := by simp [d', lineD]
  have he (T : Finset (Fin N)) (ps : List (Fin N × Fin N)) (k : Fin N) :
      S.leafS T ps ν' d' 0 k = S.leafS T ps ν d z k := by
    rw [f3cLine_leafS, f3cLine_leafS, hν', hd']
  have hu : (0 : ℂ) ∈ U := by
    refine ⟨zero_mem_halfPlane, fun T ps hp k => ?_⟩
    rw [he]
    exact hreg T ps hp k
  have hMer' : MeromorphicOn C U := fun l hl =>
    S.meromorphicAt_lpCont K (differentiable_lineNu _ _) hd hl.2
  have hC : ContinuousAt C 0 := by
    refine (S.analyticAt_lpCont K (differentiable_lineNu _ _) hd hu.2
      fun T ps hp k j => ?_).continuousAt
    rw [he]
    exact hno T ps hp k j
  have hBoth : ∀ᶠ l in atRe, S.ReGt ν' d' 0 l ∧ J l = C l := by
    filter_upwards [hFar, hbase (fun i => (n i : ℝ)) ((d z).re / 2)] with l hL hI
    have hm : Measurable (fun x : Fin N → ℝ => S.G.eval x) := (continuous_npolyEval _).measurable
    have hc : LPConvergent (fun x => S.G.eval x) (ν' l) (d' l) := by
      rw [lpConvergent_iff_re hm hpos]
      have e₁ (i : Fin N) : (ν' l i).re = n i + (w i : ℝ) * l.re := by simp [ν', lineNu]
      have e₂ : (d' l).re / 2 = (d z).re / 2 + h * l.re := by
        simp [d', lineD]
        ring
      simpa only [e₁, e₂] using hI
    have hR := S.reGt_of_lpConvergent hd hc
    exact ⟨hR, hL.trans (S.lpIntegral_eq_lpCont K hd hR)⟩
  obtain ⟨V, hVo, hVne, hVU, heq⟩ := exists_open_of_atRe hBoth
  have hev : J =ᶠ[𝓝[≠] (0 : ℂ)] C :=
    eventuallyEq_nhdsNE_of_meromorphicOn (fun l (hl : l ∈ U) => hMer l hl.1) hMer'
      (f3cLine_convex S w h K n (d z)).isPreconnected
      (fun l hl => ⟨hVU hl, fun T ps hp i =>
        lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg K)) ((heq l hl).1 T ps hp i)⟩)
      hVo hVne (fun l hl => (heq l hl).2) hu
  have hJ0 := tendsto_nhds_unique
    ((hJ.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    (hC.tendsto.mono_left nhdsWithin_le_nhds)
  exact hJ0.trans (S.lpCont_congr_value K hν' hd')

/-- The bounds that make the five-fold continuation of a sector decomposition available at unit
powers in dimension `4 - 2ε`, `|re ε| < 1/2`. -/
theorem f3cUnit_reGt (S : LPSectorData N)
    (bounds : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k,
      let f := d8UnitForm S T ps k
      (-2 : ℤ) ≤ d8UnitBase (N := N) f ∧ |f.2.2| ≤ 6)
    {ε : ℂ} (hε : |ε.re| < 1 / 2) : S.ReGt (fun _ _ => 1) d8UnitDim (-(5 : ℕ)) ε := by
  intro T ps hp k
  rw [d8UnitLeafS_re]
  let f := d8UnitForm S T ps k
  have ha : (-2 : ℝ) ≤ (d8UnitBase (N := N) f : ℝ) := by exact_mod_cast (bounds T ps hp k).1
  have hb : |(f.2.2 : ℝ)| ≤ 6 := by exact_mod_cast (bounds T ps hp k).2
  have H : |(f.2.2 : ℝ) * ε.re| < 3 := by
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right hb (abs_nonneg ε.re)]
  change (-(5 : ℕ) : ℝ) < (d8UnitBase (N := N) f : ℝ) - (f.2.2 : ℝ) * ε.re
  push_cast
  linarith [(abs_lt.mp H).2]

/-- **A unit value of f3c is the sector value** of its polynomial, at irrational dimensions. -/
theorem F3cIsUnitValue.eq_d8UnitVal_of_irr (S : LPSectorData N) {P : (Fin N → ℝ) → ℝ}
    (hP : ∀ x, P x = S.G.eval x) (hpos : ∀ x ∈ posOrthant N, 0 < P x)
    (bounds : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k,
      let f := d8UnitForm S T ps k
      (-2 : ℤ) ≤ d8UnitBase (N := N) f ∧ |f.2.2| ≤ 6 ∧
        (f.2.2 = 0 → 1 ≤ d8UnitBase (N := N) f))
    {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {n : List ℤ} {ε : ℂ} (hv : F3cIsUnitValue P I n ε)
    (hε : |ε.re| < 1 / 2) (hd : Irr (4 - 2 * ε)) :
    f3cNormalized I n ε = d8UnitVal S ε / Gamma (1 + ε) ^ 3 := by
  obtain ⟨w, h, v, -, hbase, hl, he⟩ := hv
  have H : v = S.lpCont 5 (fun _ _ => 1) d8UnitDim ε :=
    IsLPLineValue.eq_lpCont S hP hpos (d := d8UnitDim) (z := ε) hl hbase 5 (by simp)
      (f3cUnit_reGt S (fun T ps hp k => ⟨(bounds T ps hp k).1, (bounds T ps hp k).2.1⟩) hε)
      (d8Unit_regular_of_irr S (fun T ps hp k => (bounds T ps hp k).2.2) hd)
  rw [f3cNormalized, he, H]
  rfl

/-- **A unit value of f3c is the sector value** of its polynomial, at nonreal `ε`. -/
theorem F3cIsUnitValue.eq_d8UnitVal (S : LPSectorData N) {P : (Fin N → ℝ) → ℝ}
    (hP : ∀ x, P x = S.G.eval x) (hpos : ∀ x ∈ posOrthant N, 0 < P x)
    (bounds : ∀ T ps, ps ∈ (S.tree T).paths → ∀ k,
      let f := d8UnitForm S T ps k
      (-2 : ℤ) ≤ d8UnitBase (N := N) f ∧ |f.2.2| ≤ 6 ∧
        (f.2.2 = 0 → 1 ≤ d8UnitBase (N := N) f))
    {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {n : List ℤ} {ε : ℂ} (hv : F3cIsUnitValue P I n ε)
    (hε : |ε.re| < 1 / 2) (him : ε.im ≠ 0) :
    f3cNormalized I n ε = d8UnitVal S ε / Gamma (1 + ε) ^ 3 :=
  hv.eq_d8UnitVal_of_irr S hP hpos bounds hε (irr_dim_of_im_ne him)

end QED.ThreeLoopE
