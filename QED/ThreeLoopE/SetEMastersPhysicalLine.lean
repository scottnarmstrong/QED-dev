/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysicalSector
import QED.DimReg.ThreeLoopVal8ContPoint

/-!
# Six-line masters and values continued along a line of labels

An integration-by-parts certificate speaks about values that are continued from absolutely
convergent integrals along a line of powers and dimensions: at a label `ν` in dimension `d₀` one
takes the Lee–Pomeransky integral with powers `ν + w λ` in dimension `d₀ + 2 h λ`, convergent for
`re λ` large, and continues it to `λ = 0`. `SetESixLine.IsLineValue` states that `v` is such a
value; the continuation is only required to be meromorphic on `re λ > -1` and continuous at `0`.

`SetESixLine.IsLineValue.eq_lp` identifies it with the continuation in `ε` that defines the
six-line masters: at `0 < |re ε| < 1/40`, and at nonreal `ε` with `|re ε| < 1/40`, the value is
`SetESixLine.lp`. This is the uniqueness half of the identification of a certificate integral
with a master; the statement that a given certificate value is a line value is the other half.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QED.DimReg QED.DimReg.Sector
open QED.DimReg.ThreeLoop QED.DimReg.LineCont QED.ThreeLoopD
open QED.DimReg.TwoLoopSESector (atRe halfPlane eventually_re_gt exists_open_of_atRe)

namespace QED.ThreeLoopE.SetESixLine

variable (M : SetESixLine)

/-- The powers `ν + w λ`. -/
def lineNu (ν : Fin 6 → ℂ) (l : ℂ) (i : Fin 6) : ℂ := ν i + M.w i * l

theorem differentiable_lineNu (ν : Fin 6 → ℂ) (i : Fin 6) :
    Differentiable ℂ (fun l => M.lineNu ν l i) := by
  unfold lineNu
  fun_prop

/-- `v` is the value at `λ = 0` of a continuation, meromorphic on `re λ > -1` and continuous at
`0`, of the Lee–Pomeransky integrals with powers `ν + w λ` in dimension `d₀ + 2 h λ`. -/
def IsLineValue (ν : Fin 6 → ℂ) (d₀ v : ℂ) : Prop :=
  ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧ J 0 = v ∧
    ∀ᶠ l in atRe, J l = lpIntegral (fun x => M.G.eval x) (M.lineNu ν l) (lineD M.h d₀ l)

theorem eval_line (f : AffForm) (ν : Fin 6 → ℂ) (d l : ℂ) :
    f.eval (M.lineNu ν l) (lineD M.h d l) = f.eval ν d + (slopeZ M.w M.h f : ℂ) * l := by
  simp only [AffForm.eval, lineNu, lineD, slopeZ, sum_map_finRange]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem leafS_line_re (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (k : Fin 6)
    (ν : Fin 6 → ℂ) (d l : ℂ) :
    (M.sector.leafS T ps (M.lineNu ν) (lineD M.h d) l k).re =
      ((M.leaf T ps k).eval ν d).re + (slopeZ M.w M.h (M.leaf T ps k) : ℝ) * l.re := by
  rw [M.leafS_eq, M.eval_line]
  simp only [add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]

/-- The line enters the region of absolute convergence. -/
theorem eventually_reGt (ν : Fin 6 → ℂ) (d : ℂ) :
    ∀ᶠ l in atRe, M.sector.ReGt (M.lineNu ν) (lineD M.h d) 0 l := by
  unfold LPSectorData.ReGt
  refine eventually_all.mpr fun T => ?_
  have hP : {ps | ps ∈ (M.sector.tree T).paths}.Finite := (M.sector.tree T).paths.finite_toSet
  refine (eventually_all_finite hP (l := atRe) (p := fun ps l =>
    ∀ k, 0 < (M.sector.leafS T ps (M.lineNu ν) (lineD M.h d) l k).re)).2 fun ps hps =>
      eventually_all.mpr fun k => ?_
  let f := M.leaf T ps k
  filter_upwards [eventually_re_gt |(f.eval ν d).re|] with l hl
  rw [M.leafS_line_re]
  have hR : (1 : ℝ) ≤ slopeZ M.w M.h f := by exact_mod_cast M.slope_pos hps k
  have h₀ := abs_nonneg (f.eval ν d).re
  have h₁ := neg_le_abs (f.eval ν d).re
  have h₂ := mul_le_mul_of_nonneg_right hR (h₀.trans hl.le)
  change 0 < (f.eval ν d).re + (slopeZ M.w M.h f : ℝ) * l.re
  linarith

/-- The Lee–Pomeransky integrals on the line converge absolutely for `re λ` large. -/
theorem eventually_lpConvergent_line (ν : Fin 6 → ℂ) (d : ℂ) :
    ∀ᶠ l in atRe, LPConvergent (fun x => M.G.eval x) (M.lineNu ν l) (lineD M.h d l) := by
  filter_upwards [M.eventually_reGt ν d] with l hl
  exact M.sector.lpConvergent_of_re (differentiable_lineD _ _) hl

private theorem convex_line (ν : Fin 6 → ℂ) (d : ℂ) :
    Convex ℝ (halfPlane ∩ {l | M.sector.ReGt (M.lineNu ν) (lineD M.h d) (-1) l}) := by
  refine (convex_halfSpace_re_gt (-1)).inter ?_
  intro x hx y hy a b ha hb hab T ps hps k
  have h₁ := hx T ps hps k
  have h₂ := hy T ps hps k
  rw [M.leafS_line_re] at h₁ h₂ ⊢
  simp only [add_re, smul_re, smul_eq_mul]
  by_cases ha' : a = 0
  · have hb' : b = 1 := by linarith
    simp only [ha', hb', zero_mul, one_mul, zero_add]
    exact h₂
  · have h₃ := mul_lt_mul_of_pos_left h₁ (lt_of_le_of_ne ha (Ne.symm ha'))
    have h₄ := mul_le_mul_of_nonneg_left h₂.le hb
    nlinarith [congrArg (fun r : ℝ => r * (((M.leaf T ps k).eval ν d).re + 1)) hab]

variable {M}

/-- **Uniqueness of the continued value.** A line value at unit powers (or with the squared
line) in dimension `4 - 2ε` is the value of the continuation in `ε`. -/
theorem IsLineValue.eq_lp {dotted : Bool} {ε v : ℂ} (hv : M.IsLineValue (M.nu dotted) (4 - 2 * ε) v)
    (hε : |ε.re| < 1 / 40) (hε' : dotted = true ∨ ε ≠ 0) : v = M.lp dotted ε := by
  obtain ⟨J, hMer, hCont, rfl, hFar⟩ := hv
  let ν := M.lineNu (M.nu dotted)
  let d := lineD M.h (4 - 2 * ε)
  let U := halfPlane ∩ {l | M.sector.ReGt ν d (-1) l}
  let C := M.sector.lpCont 1 ν d
  have hDiffν : ∀ i, Differentiable ℂ (fun l => ν l i) := M.differentiable_lineNu _
  have hDiffd : Differentiable ℂ d := differentiable_lineD _ _
  have hMer' : MeromorphicOn C U := by
    intro l hl
    have h : M.sector.ReGt ν d (-1) l := hl.2
    exact M.sector.meromorphicAt_lpCont 1 hDiffν hDiffd (by simpa only [Nat.cast_one] using h)
  have hν : ν 0 = M.nu dotted := by
    funext i
    simp [ν, lineNu]
  have hd : d 0 = i3PhysDim ε := by simp [d, lineD, i3PhysDim]
  have he (T : Finset (Fin 6)) (ps : List (Fin 6 × Fin 6)) (k : Fin 6) :
      M.sector.leafS T ps ν d 0 k =
        M.sector.leafS T ps (fun _ => M.nu dotted) i3PhysDim ε k := by
    rw [M.leafS_eq, M.leafS_eq, hν, hd]
  have h0 : M.sector.ReGt ν d (-1) 0 := by
    intro T ps hp k
    rw [he]
    exact M.reGt_neg_one dotted hε T ps hp k
  have hC : ContinuousAt C 0 := by
    refine (M.sector.analyticAt_lpCont 1 hDiffν hDiffd
      (by simpa only [Nat.cast_one] using h0) fun T ps hp k j => ?_).continuousAt
    rw [he]
    exact M.leafS_ne dotted hε hε' hp k j
  have hf : ∀ᶠ l in atRe, M.sector.ReGt ν d 0 l ∧ J l = C l := by
    filter_upwards [hFar, M.eventually_reGt (M.nu dotted) (4 - 2 * ε)] with l hl hc
    exact ⟨hc, hl.trans (M.sector.lpIntegral_eq_lpCont 1 hDiffd hc)⟩
  obtain ⟨V, hV, hVne, hVU, hVEq⟩ := exists_open_of_atRe hf
  have hVU' : V ⊆ U := fun l hl => ⟨hVU hl, fun T ps hp k =>
    lt_trans (by norm_num) ((hVEq l hl).1 T ps hp k)⟩
  have hc : J =ᶠ[𝓝[≠] (0 : ℂ)] C :=
    eventuallyEq_nhdsNE_of_meromorphicOn (fun l (hl : l ∈ U) => hMer l hl.1) hMer'
      (M.convex_line _ _).isPreconnected hVU' hV hVne (fun l hl => (hVEq l hl).2)
      ⟨by norm_num [halfPlane], h0⟩
  have hJ0 := tendsto_nhds_unique
    ((hCont.tendsto.mono_left nhdsWithin_le_nhds).congr' hc)
    (hC.tendsto.mono_left nhdsWithin_le_nhds)
  exact hJ0.trans (M.sector.lpCont_congr_value 1 hν hd)

/-- The normalized line value is the master. -/
theorem IsLineValue.normalized_eq_master {dotted : Bool} {ε v : ℂ}
    (hv : M.IsLineValue (M.nu dotted) (4 - 2 * ε) v)
    (hε : |ε.re| < 1 / 40) (hε' : dotted = true ∨ ε ≠ 0) :
    Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - if dotted then 7 else 6) * v /
      Gamma (1 + ε) ^ 3 = M.master dotted ε := by
  rw [hv.eq_lp hε hε', M.master_eq]

end QED.ThreeLoopE.SetESixLine
