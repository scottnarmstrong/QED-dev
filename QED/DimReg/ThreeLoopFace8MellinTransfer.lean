/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinExpansion

/-!
# Transferring a differentiated integral to a line with fixed coordinates

After the Mellin steps, all labels are positive. Each monomial integral may
therefore be transported to a line on which the variables to be integrated
out have constant exponent. The finite sum is continuous at the common
endpoint and its value is independent of the chosen line.
-/

public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe halfPlane Irr eventually_list)

namespace QED.DimReg.LineCont

variable {N : ℕ}

open ThreeLoop

private def precompPowTerm (g : ℂ → ℂ) (t : PowTerm N) : PowTerm N :=
  ⟨t.c ∘ g, t.Q, t.j⟩

private theorem precompPowTerms (P : MvPolynomial (Fin N) ℝ) (g : ℂ → ℂ)
    (w : List (Fin N)) :
    (powTerms P id w).map (precompPowTerm g) = powTerms P g w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    rw [powTerms_append, powTerms_append, List.map_flatMap, ← ih, List.flatMap_map]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun t _ => ?_)
    rfl

theorem powFamily_comp_param (P : MvPolynomial (Fin N) ℝ) (g : ℂ → ℂ)
    (w : List (Fin N)) (z : ℂ) (x : Fin N → ℝ) :
    powFamily P g w z x = powFamily P id w (g z) x := by
  unfold powFamily
  rw [← precompPowTerms P g w, List.map_map]
  rfl

/-- A weighted polynomial derivative continues along the specified line whenever all
its shifted monomial integrals converge there for large real parameter. Its endpoint
recovers the original normalized value via the shifted Gamma factor. -/
theorem LineFamily.exists_mellinDerivativeLine (F : LineFamily N)
    (P : MvPolynomial (Fin N) ℝ) (hP : ∀ x, MvPolynomial.eval x P = F.S.G.eval x)
    (w : List (Fin N)) (n : Fin N → ℤ) (hw : ∀ i, 1 ≤ n i + (w.count i : ℤ))
    {d : ℂ} (hd : Irr d) (v : Fin N → ℕ) (h : ℕ)
    (hc : ∀ t ∈ powTerms P id w, ∀ α ∈ t.Q.support, ∀ᶠ l in atRe,
      LPConvergent (fun x => F.S.G.eval x)
        (lineNu v (mellinTermLabel n w fun i => α i) l) (lineD h (d + 2 * t.j) l)) :
    ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧
      F.val n d = (-1) ^ w.length * F.mellinPowerFactor n d w 0 * J 0 ∧
      ∀ᶠ l in atRe, J l =
        ∫ x in posOrthant N, mellinWeightIter (mellinShiftIter (lineNu v n l) w) x *
          powFamily P (fun z => lineD h d z / 2) w l x := by
  classical
  let L := powTerms P id w
  have hex (t : {t : PowTerm N // t ∈ L}) (α : {α : Fin N →₀ ℕ // α ∈ t.val.Q.support}) :
      ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧
        J 0 = F.Jline (mellinTermLabel n w fun i => α.val i) (d + 2 * t.val.j) 0 ∧
        ∀ᶠ l in atRe, J l = lpIntegral (fun x => F.S.G.eval x)
          (lineNu v (mellinTermLabel n w fun i => α.val i) l) (lineD h (d + 2 * t.val.j) l) := by
    refine F.exists_lpLine_pos_of_eventually_converges v h _ ?_
      (irr_add_two_mul hd t.val.j) (hc t.val t.property α.val α.property)
    intro i
    unfold mellinTermLabel
    have := hw i
    omega
  choose J hMer hCont hzero hfar using hex
  let a := fun l => lineD h d l / 2
  let g (t : {t : PowTerm N // t ∈ L}) (α : {α : Fin N →₀ ℕ // α ∈ t.val.Q.support})
      (l : ℂ) := (t.val.c (a l) * (t.val.Q.coeff α.val : ℂ)) * J t α l
  let Y : ℂ → ℂ := fun l => (L.attach.map fun t => ∑ α ∈ t.val.Q.support.attach, g t α l).sum
  have hCoeff (t : {t : PowTerm N // t ∈ L}) (α : {α : Fin N →₀ ℕ // α ∈ t.val.Q.support})
      (l : ℂ) : AnalyticAt ℂ (fun z => t.val.c (a z) * (t.val.Q.coeff α.val : ℂ)) l := by
    exact (((differentiable_c_powTerms differentiable_id w t.val t.property).comp
      ((differentiable_lineD h d).div_const 2)).mul_const _).analyticAt l
  have hYMer : MeromorphicOn Y halfPlane := by
    refine TwoLoopSESector.meromorphicOn_list_sum _ fun t _ l hl => ?_
    refine MeromorphicAt.fun_sum fun α _ => ?_
    exact (hCoeff t α l).meromorphicAt.mul (hMer t α l hl)
  have hYCont : ContinuousAt Y 0 := by
    refine TwoLoopSESector.tendsto_list_sum _ fun t _ => ?_
    refine tendsto_finsetSum _ fun α _ => ?_
    exact (hCoeff t α 0).continuousAt.mul (hCont t α)
  refine ⟨Y, hYMer, hYCont, ?_, ?_⟩
  · rw [F.val_eq_mellinPowerLine P hP n hd w hw]
    unfold LineFamily.mellinPowerLine Y
    congr 1
    rw [← precompPowTerms P (fun z => lineD F.h d z / 2) w, List.map_map]
    rw [show powTerms P id w = L from rfl]
    rw (occs := .pos [1]) [← List.attach_map_subtype_val L]
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, precompPowTerm]
    rw [← Finset.sum_attach t.val.Q.support]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [g, a, hzero, lineD, mul_zero, add_zero]
  · have hJ := eventually_list L.attach fun t =>
      (eventually_all_finite t.val.Q.support.attach.finite_toSet).2 fun α _ => hfar t α
    have hC := eventually_list L.attach fun t =>
      (eventually_all_finite t.val.Q.support.finite_toSet).2 fun α hα => hc t.val t.property α hα
    filter_upwards [hJ, hC] with l hj hc'
    have hΔ (j : ℕ) : 2 * a l + 2 * j = lineD h (d + 2 * j) l := by
      unfold a lineD
      ring
    have hm := integral_mellinWeight_powFamily P a w (mellinShiftIter (lineNu v n l) w) l
    rw [← precompPowTerms P a w] at hm
    have he := (hm (fun t ht α hα => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.1 ht
      simp only [precompPowTerm] at hα ⊢
      rw [← lineNu_mellinTermLabel, hΔ]
      simpa only [hP] using hc' ⟨t₀, ht₀⟩ (List.mem_attach L _) α hα)).2
    rw [he, List.map_map]
    unfold Y
    symm
    rw [show powTerms P id w = L from rfl]
    rw (occs := .pos [1]) [← List.attach_map_subtype_val L]
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply, precompPowTerm]
    rw [← Finset.sum_attach t.val.Q.support]
    refine Finset.sum_congr rfl fun α hα => ?_
    simp only [g, hj t ht α hα, hP, hΔ,
      ← lineNu_mellinTermLabel]

end QED.DimReg.LineCont
