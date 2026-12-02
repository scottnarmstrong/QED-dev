/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8MellinIter
public import QED.DimReg.ThreeLoopFace8MellinLine
import Mathlib.Data.List.Infix

/-!
# Weighted polynomial derivatives as shifted LP integrands

The differentiated polynomial power has finitely many monomial terms. The
shifted Lee–Pomeransky integrals are indexed by their powers and exponents,
so the Mellin identity can be transferred through their sector continuations.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe halfPlane Irr eventually_list)

namespace QED.DimReg.LineCont

variable {N : ℕ}

open ThreeLoop

/-- The label of a monomial in a derivative after Mellin integration by parts. -/
def mellinTermLabel (n : Fin N → ℤ) (w : List (Fin N)) (α : Fin N → ℕ) : Fin N → ℤ :=
  fun i => n i + (w.count i : ℤ) + (α i : ℤ)

theorem lineNu_mellinTermLabel (v : Fin N → ℕ) (n : Fin N → ℤ) (w : List (Fin N))
    (α : Fin N → ℕ) (l : ℂ) :
    lineNu v (mellinTermLabel n w α) l =
      natShift (mellinShiftIter (lineNu v n l) w) α := by
  funext i
  simp only [lineNu, mellinTermLabel, natShift, mellinShiftIter]
  push_cast
  ring

/-- The derivative word expansion under any Mellin weight. -/
theorem mellinWeight_powFamily (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ)
    (w : List (Fin N)) (ν : Fin N → ℂ) (l : ℂ) {x : Fin N → ℝ} (hx : x ∈ posOrthant N) :
    mellinWeightIter ν x * powFamily P a w l x =
      ((powTerms P a w).map fun t => ∑ α ∈ t.Q.support,
        (t.c l * (t.Q.coeff α : ℂ)) *
          lpIntegrand (fun y => MvPolynomial.eval y P) (natShift ν fun i => α i)
            (2 * a l + 2 * t.j) x).sum := by
  unfold powFamily
  rw [← list_sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  have he : lpIntegrand (fun y => MvPolynomial.eval y P) ν (2 * a l + 2 * t.j) x =
        mellinWeightIter ν x * ((MvPolynomial.eval x P : ℝ) : ℂ) ^ (-(a l + t.j)) := by
      unfold lpIntegrand mellinWeightIter
      rw [show -( (2 * a l + 2 * (t.j : ℂ)) / 2) = -(a l + t.j) by ring]
  simp only [PowTerm.eval, MvPolynomial.eval_eq' x t.Q, ofReal_sum,
      ofReal_mul]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [lpIntegrand_natShift _ ν _ _ hx, he]
  simp only [monoEval]
  ring

/-- If all monomial shifts converge, the weighted derivative is integrable and its integral
is the finite sum of shifted integrals. -/
theorem integral_mellinWeight_powFamily (P : MvPolynomial (Fin N) ℝ) (a : ℂ → ℂ)
    (w : List (Fin N)) (ν : Fin N → ℂ) (l : ℂ)
    (hc : ∀ t ∈ powTerms P a w, ∀ α ∈ t.Q.support,
      LPConvergent (fun x => MvPolynomial.eval x P) (natShift ν fun i => α i)
        (2 * a l + 2 * t.j)) :
    IntegrableOn (fun x => mellinWeightIter ν x * powFamily P a w l x) (posOrthant N) ∧
    (∫ x in posOrthant N, mellinWeightIter ν x * powFamily P a w l x) =
      ((powTerms P a w).map fun t => ∑ α ∈ t.Q.support,
        (t.c l * (t.Q.coeff α : ℂ)) *
          lpIntegral (fun y => MvPolynomial.eval y P) (natShift ν fun i => α i)
            (2 * a l + 2 * t.j)).sum := by
  let g (t : PowTerm N) (α : Fin N →₀ ℕ) (x : Fin N → ℝ) :=
    (t.c l * (t.Q.coeff α : ℂ)) *
      lpIntegrand (fun y => MvPolynomial.eval y P) (natShift ν fun i => α i)
        (2 * a l + 2 * t.j) x
  have hg (t : PowTerm N) (ht : t ∈ powTerms P a w) (α : Fin N →₀ ℕ) (hα : α ∈ t.Q.support) :
      IntegrableOn (g t α) (posOrthant N) := (hc t ht α hα).const_mul _
  have hs (t : PowTerm N) (ht : t ∈ powTerms P a w) :
      IntegrableOn (fun x => ∑ α ∈ t.Q.support, g t α x) (posOrthant N) :=
    integrable_finsetSum _ (hg t ht)
  have he (x : Fin N → ℝ) (hx : x ∈ posOrthant N) :
      mellinWeightIter ν x * powFamily P a w l x =
        ((powTerms P a w).map fun t => ∑ α ∈ t.Q.support, g t α x).sum :=
    mellinWeight_powFamily P a w ν l hx
  refine ⟨?_, ?_⟩
  · exact (integrableOn_list_sum _ hs).congr_fun (fun x hx => (he x hx).symm)
      (measurableSet_posOrthant N)
  · rw [setIntegral_congr_fun (measurableSet_posOrthant N) he, integral_list_sum _ hs]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [integral_finsetSum _ (hg t ht)]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [g, lpIntegral]
    rw [integral_const_mul]

namespace LineFamily

/-- The factor left outside an integral after shifting the reciprocal Gamma factors in
the integrated coordinates. -/
noncomputable def mellinPowerFactor (F : LineFamily N) (n : Fin N → ℤ) (d : ℂ)
    (w : List (Fin N)) (l : ℂ) : ℂ :=
  Gamma (lineD F.h d l / 2) *
    (Gamma (F.Lp * lineD F.h d l / 2 - ∑ i, lineNu F.w n l i))⁻¹ *
    ∏ i, (Gamma (mellinShiftIter (lineNu F.w n l) w i))⁻¹

/-- The finite continued sum after a word of Mellin integrations by parts. -/
noncomputable def mellinPowerLine (F : LineFamily N) (P : MvPolynomial (Fin N) ℝ)
    (n : Fin N → ℤ) (d : ℂ) (w : List (Fin N)) (l : ℂ) : ℂ :=
  (-1) ^ w.length * F.mellinPowerFactor n d w l *
    ((powTerms P (fun z => lineD F.h d z / 2) w).map fun t =>
      ∑ α ∈ t.Q.support, (t.c l * (t.Q.coeff α : ℂ)) *
        F.Jline (mellinTermLabel n w fun i => α i) (d + 2 * t.j) l).sum

private theorem eventually_mellinPowerLine_eq (F : LineFamily N)
    (P : MvPolynomial (Fin N) ℝ) (hP : ∀ x, MvPolynomial.eval x P = F.S.G.eval x)
    (n : Fin N → ℤ) (d : ℂ) (w : List (Fin N)) :
    F.Iline n d =ᶠ[atRe] F.mellinPowerLine P n d w := by
  let a := fun l => lineD F.h d l / 2
  have hi := eventually_list w.inits fun u =>
    eventually_list (powTerms P a u) fun t =>
      (eventually_all_finite t.Q.support.finite_toSet).2 fun α _ =>
        F.eventually_Jline_eq (mellinTermLabel n u fun i => α i) (d + 2 * t.j)
  filter_upwards [hi, F.eventually_Jline_eq n d] with l hi hl
  have hy (u : List (Fin N)) (hu : u <+: w) :=
    integral_mellinWeight_powFamily P a u (mellinShiftIter (lineNu F.w n l) u) l
      (fun t ht α hα => by
        have h := (hi u ((List.mem_inits u w).2 hu) t ht α hα).1
        rw [lineNu_mellinTermLabel] at h
        have he : 2 * a l + 2 * t.j = lineD F.h (d + 2 * t.j) l := by
          unfold a lineD
          ring
        simpa only [he, hP] using h)
  have hDer := integral_mellinWeight_iterated (fun u x => powFamily P a u l x)
    (lineNu F.w n l) w
    (fun u b _ x hx => hasDerivAt_powFamily (P := P) (a := a) u l b (by rw [hP]; exact F.pos x hx))
    (fun u hu => (hy u hu).1)
  have hIntegral : (∫ x in posOrthant N,
      mellinWeightIter (lineNu F.w n l) x * powFamily P a [] l x) =
      lpIntegral (fun x => F.S.G.eval x) (lineNu F.w n l) (lineD F.h d l) := by
    simp only [powFamily_nil, hP, mellinWeightIter, lpIntegral, lpIntegrand, a]
  have hOut : (∫ x in posOrthant N,
      mellinWeightIter (mellinShiftIter (lineNu F.w n l) w) x * powFamily P a w l x) =
      ((powTerms P a w).map fun t => ∑ α ∈ t.Q.support, (t.c l * (t.Q.coeff α : ℂ)) *
        F.Jline (mellinTermLabel n w fun i => α i) (d + 2 * t.j) l).sum := by
    rw [(hy w List.prefix_rfl).2]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    refine Finset.sum_congr rfl fun α hα => ?_
    have he : 2 * a l + 2 * t.j = lineD F.h (d + 2 * t.j) l := by
      unfold a lineD
      ring
    rw [he, ← lineNu_mellinTermLabel]
    simp only [hP, (hi w ((List.mem_inits w w).2 List.prefix_rfl) t ht α hα).2]
  rw [hIntegral, hOut] at hDer
  rw [Iline, ← hl.2, normF, mellinPowerLine, mellinPowerFactor]
  linear_combination
    (Gamma (lineD F.h d l / 2) *
      (Gamma (F.Lp * lineD F.h d l / 2 - ∑ i, lineNu F.w n l i))⁻¹) * hDer

private theorem meromorphicAt_mellinPowerFactor (F : LineFamily N) (n : Fin N → ℤ)
    (d : ℂ) (w : List (Fin N)) (l : ℂ) : MeromorphicAt (F.mellinPowerFactor n d w) l := by
  have hD : MeromorphicAt (fun z => Gamma (lineD F.h d z / 2)) l :=
    (Meromorphic.Gamma _).comp_analyticAt (by unfold lineD; fun_prop)
  have hScale : AnalyticAt ℂ (fun z => (Gamma (F.Lp * lineD F.h d z / 2 -
      ∑ i, lineNu F.w n z i))⁻¹) l :=
    TwoLoopSESector.analyticAt_inv_Gamma_comp (by unfold lineD lineNu; fun_prop)
  have hG : AnalyticAt ℂ (fun z => ∏ i, (Gamma (mellinShiftIter (lineNu F.w n z) w i))⁻¹) l :=
    Finset.analyticAt_fun_prod _ fun i _ =>
      TwoLoopSESector.analyticAt_inv_Gamma_comp (by unfold mellinShiftIter lineNu; fun_prop)
  exact (hD.mul hScale.meromorphicAt).mul hG.meromorphicAt

private theorem continuousAt_mellinPowerFactor (F : LineFamily N) (n : Fin N → ℤ)
    {d : ℂ} (hd : Irr d) (w : List (Fin N)) : ContinuousAt (F.mellinPowerFactor n d w) 0 := by
  have hD : ContinuousAt (fun z => Gamma (lineD F.h d z / 2)) 0 := by
    refine ((differentiableAt_Gamma _ fun k hk => hd (-2 * k) ?_).continuousAt).comp
      (f := fun z => lineD F.h d z / 2) (by unfold lineD; fun_prop)
    simp only [lineD, mul_zero, add_zero] at hk
    push_cast
    linear_combination 2 * hk
  have hScale : AnalyticAt ℂ (fun z => (Gamma (F.Lp * lineD F.h d z / 2 -
      ∑ i, lineNu F.w n z i))⁻¹) 0 :=
    TwoLoopSESector.analyticAt_inv_Gamma_comp (by unfold lineD lineNu; fun_prop)
  have hG : AnalyticAt ℂ (fun z => ∏ i, (Gamma (mellinShiftIter (lineNu F.w n z) w i))⁻¹) 0 :=
    Finset.analyticAt_fun_prod _ fun i _ =>
      TwoLoopSESector.analyticAt_inv_Gamma_comp (by unfold mellinShiftIter lineNu; fun_prop)
  exact (hD.mul hScale.continuousAt).mul hG.continuousAt

/-- After sufficiently many coordinate integrations by parts, the value is a finite sum of
sector continuations evaluated at positive shifted labels. -/
theorem val_eq_mellinPowerLine (F : LineFamily N)
    (P : MvPolynomial (Fin N) ℝ) (hP : ∀ x, MvPolynomial.eval x P = F.S.G.eval x)
    (n : Fin N → ℤ) {d : ℂ} (hd : Irr d) (w : List (Fin N))
    (hw : ∀ i, 1 ≤ n i + (w.count i : ℤ)) :
    F.val n d = F.mellinPowerLine P n d w 0 := by
  let a := fun l => lineD F.h d l / 2
  have ha : Differentiable ℂ a := (differentiable_lineD F.h d).div_const _
  have cm (t : PowTerm N) (ht : t ∈ powTerms P a w) (α : Fin N →₀ ℕ) (z : ℂ) :
      AnalyticAt ℂ (fun l => t.c l * (t.Q.coeff α : ℂ)) z :=
    ((differentiable_c_powTerms ha w t ht).mul_const _).analyticAt z
  have hMer : MeromorphicOn (F.mellinPowerLine P n d w) halfPlane := by
    intro z hz
    refine (analyticAt_const.meromorphicAt.mul (F.meromorphicAt_mellinPowerFactor n d w z)).mul ?_
    refine TwoLoopSESector.meromorphicOn_list_sum _ (fun t ht l hl => ?_) z hz
    refine MeromorphicAt.fun_sum fun α _ => ?_
    exact (cm t ht α l).meromorphicAt.mul
      (F.meromorphicOn_Jline (mellinTermLabel n w fun i => α i) (d + 2 * t.j) l hl)
  have he := TwoLoopSESector.eventuallyEq_nhdsNE_of_atRe (F.meromorphicOn_Iline n d)
    hMer (F.eventually_mellinPowerLine_eq P hP n d w) TwoLoopSESector.zero_mem_halfPlane
  have hsum : Tendsto (fun z => ((powTerms P a w).map fun t =>
      ∑ α ∈ t.Q.support, (t.c z * (t.Q.coeff α : ℂ)) *
        F.Jline (mellinTermLabel n w fun i => α i) (d + 2 * t.j) z).sum)
      (𝓝[≠] (0 : ℂ)) (𝓝 (((powTerms P a w).map fun t =>
      ∑ α ∈ t.Q.support, (t.c 0 * (t.Q.coeff α : ℂ)) *
        F.Jline (mellinTermLabel n w fun i => α i) (d + 2 * t.j) 0).sum)) := by
    refine TwoLoopSESector.tendsto_list_sum _ fun t ht => ?_
    refine tendsto_finsetSum _ fun α _ => ?_
    have hc : ∀ i, 1 ≤ mellinTermLabel n w (fun i => α i) i := by
      intro i
      unfold mellinTermLabel
      have := hw i
      omega
    exact ((cm t ht α 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      ((F.continuousAt_Jline_pos hc (irr_add_two_mul hd t.j)).tendsto.mono_left nhdsWithin_le_nhds)
  have hout : Tendsto (F.mellinPowerLine P n d w) (𝓝[≠] (0 : ℂ))
      (𝓝 (F.mellinPowerLine P n d w 0)) :=
    (tendsto_const_nhds.mul ((F.continuousAt_mellinPowerFactor n hd w).tendsto.mono_left
      nhdsWithin_le_nhds)).mul hsum
  exact tendsto_nhds_unique ((F.tendsto_Iline n hd).congr' he) hout

end LineFamily

end QED.DimReg.LineCont
