/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinSlice

/-!
# Continuation of derivatives on a polynomial slice

A slice can retain derivatives with respect to coordinates that have already
been set to zero. The surviving monomials have positive shifted indices
after Mellin shifting, so their continuations are regular at the endpoint.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe halfPlane Irr eventually_list)

namespace QED.DimReg.LineCont

open ThreeLoop

variable {N M : ℕ}

/-- The endpoint sum for a differentiated slice. -/
noncomputable def LineFamily.mellinSliceValue (F : LineFamily M)
    (P : MvPolynomial (Fin N) ℝ) (w : List (Fin N)) (f : Fin M ↪ Fin N)
    (n : Fin M → ℤ) (d : ℂ) : ℂ :=
  ((powTerms P id w).map fun t => ∑ α ∈ t.Q.support,
    open Classical in
    if ∀ i ∉ Set.range f, α i = 0 then
      t.c (d / 2) * (t.Q.coeff α : ℂ) *
        F.Jline (fun i => n i + (α (f i) : ℤ)) (d + 2 * t.j) 0
    else 0).sum

private theorem lineNu_addNat (v : Fin M → ℕ) (n : Fin M → ℤ) (β : Fin M → ℕ) (l : ℂ) :
    lineNu v (fun i => n i + (β i : ℤ)) l = natShift (lineNu v n l) β := by
  funext i
  simp only [lineNu, natShift, Int.cast_add, Int.cast_natCast]
  ring

/-- On each convergent contour the differentiated slice extends meromorphically
and has the same endpoint value. -/
theorem LineFamily.exists_mellinSliceLine (F : LineFamily M)
    (P : MvPolynomial (Fin N) ℝ) (w : List (Fin N)) (f : Fin M ↪ Fin N)
    (hP : ∀ x, MvPolynomial.eval (mellinZeroExtend f x) P = F.S.G.eval x)
    (n : Fin M → ℤ) (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d)
    (v : Fin M → ℕ) (h : ℕ)
    (hc : ∀ t ∈ powTerms P id w, ∀ α ∈ t.Q.support, ∀ᶠ l in atRe,
      LPConvergent (fun x => F.S.G.eval x)
        (lineNu v (fun i => n i + (α (f i) : ℤ)) l) (lineD h (d + 2 * t.j) l)) :
    ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧
      J 0 = F.mellinSliceValue P w f n d ∧
      ∀ᶠ l in atRe, J l =
        ∫ x in posOrthant M, mellinWeightIter (lineNu v n l) x *
          powFamily P id w (lineD h d l / 2) (mellinZeroExtend f x) := by
  classical
  let L := powTerms P id w
  have he (t : {t : PowTerm N // t ∈ L}) (α : {α : Fin N →₀ ℕ // α ∈ t.val.Q.support}) :
      ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧
        J 0 = F.Jline (fun i => n i + (α.val (f i) : ℤ)) (d + 2 * t.val.j) 0 ∧
        ∀ᶠ l in atRe, J l = lpIntegral (fun x => F.S.G.eval x)
          (lineNu v (fun i => n i + (α.val (f i) : ℤ)) l) (lineD h (d + 2 * t.val.j) l) := by
    refine F.exists_lpLine_pos_of_eventually_converges v h _ ?_
      (irr_add_two_mul hd t.val.j) (hc t.val t.property α.val α.property)
    intro i
    have := hn i
    omega
  choose J hMer hCont hzero hfar using he
  let a := fun l => lineD h d l / 2
  let g (t : {t : PowTerm N // t ∈ L}) (α : {α : Fin N →₀ ℕ // α ∈ t.val.Q.support})
      (l : ℂ) :=
    if ∀ j ∉ Set.range f, α.val j = 0 then
      (t.val.c (a l) * (t.val.Q.coeff α.val : ℂ)) * J t α l
    else 0
  let Y : ℂ → ℂ := fun l => (L.attach.map fun t => ∑ α ∈ t.val.Q.support.attach, g t α l).sum
  have ha (t : {t : PowTerm N // t ∈ L}) (α : {α : Fin N →₀ ℕ // α ∈ t.val.Q.support})
      (l : ℂ) : AnalyticAt ℂ (fun z => t.val.c (a z) * (t.val.Q.coeff α.val : ℂ)) l := by
    exact (((differentiable_c_powTerms differentiable_id w t.val t.property).comp
      ((differentiable_lineD h d).div_const 2)).mul_const _).analyticAt l
  have hYMer : MeromorphicOn Y halfPlane := by
    refine TwoLoopSESector.meromorphicOn_list_sum _ fun t _ l hl => ?_
    refine MeromorphicAt.fun_sum fun α _ => ?_
    change MeromorphicAt (fun z => g t α z) l
    by_cases hα : ∀ j ∉ Set.range f, α.val j = 0
    · simpa only [g, ite_eq_left hα] using (ha t α l).meromorphicAt.fun_mul (hMer t α l hl)
    · simp only [g, ite_eq_right hα]
      exact analyticAt_const.meromorphicAt
  have hYCont : ContinuousAt Y 0 := by
    refine TwoLoopSESector.tendsto_list_sum _ fun t _ => ?_
    refine tendsto_finsetSum _ fun α _ => ?_
    change ContinuousAt (fun z => g t α z) 0
    by_cases hα : ∀ j ∉ Set.range f, α.val j = 0
    · simpa only [g, ite_eq_left hα] using (ha t α 0).continuousAt.fun_mul (hCont t α)
    · simp only [g, ite_eq_right hα, continuousAt_const]
  refine ⟨Y, hYMer, hYCont, ?_, ?_⟩
  · unfold Y LineFamily.mellinSliceValue
    symm
    rw [show powTerms P id w = L from rfl]
    rw (occs := .pos [1]) [← List.attach_map_subtype_val L]
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply]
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
    have hm := integral_mellinWeight_powFamily_slice P id w (a l) f (lineNu v n l)
      (fun t ht α hα => by
        change LPConvergent _ _ (2 * a l + 2 * t.j)
        rw [← lineNu_addNat, hΔ]
        simpa only [hP] using hc' ⟨t, ht⟩ (List.mem_attach L _) α hα)
    rw [hm]
    unfold Y
    symm
    rw [show powTerms P id w = L from rfl]
    rw (occs := .pos [1]) [← List.attach_map_subtype_val L]
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply]
    rw [← Finset.sum_attach t.val.Q.support]
    refine Finset.sum_congr rfl fun α hα => ?_
    simp only [g, hj t ht α hα, hP, id, a, ← lineNu_addNat, hΔ]

end QED.DimReg.LineCont
