/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopRainbowProjective
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.Ring

/-!
# The scalar label sum on the auxiliary line

The line through the shifted labels of
\`QED/DimReg/LadderBridgeLabels.lean\` varies the indices and dimension
together. The Gamma factors in this sum cancel the scalar normalization
before taking the limit back to the integer labels.
-/

public section

open MeasureTheory Set Complex Filter Topology

namespace QED.DimReg.LadderBridge

open QED.DimReg.LineCont QED.DimReg.TwoLoopRainbow
open QED.DimReg.TwoLoopSESector (Irr halfPlane)
open QED.Integration.Feynman (simplexPoint)
open QED.Integration.ChengWu (openSimplex)
open QED.DimReg.LPChange (measurableSet_openSimplex)

/-- The normalized line value of one monomial, with the Gamma factors restored. -/
@[expose] noncomputable def ladderLineTerm (d l : ℂ) (m : LadderMonomial) : ℂ :=
  ladderMonomialCoeff d m *
    (∏ i : Fin 4, Gamma (lineNu rainbowFamily.w (ladderScalarLabel m) l i)) *
    rainbowFamily.Iline (ladderScalarLabel m) (d + 6) l

/-- The sum of both shifted numerator contributions before continuing to \(l=0\). -/
@[expose] noncomputable def ladderLineValue (d l : ℂ) : ℂ :=
  (ladderMonomialsNoPair.map (ladderLineTerm d l)).sum +
    (ladderMonomialsOnePair.map (ladderLineTerm d l)).sum

private theorem ladderScalarLabel_pos (m : LadderMonomial) (i : Fin 4) :
    1 ≤ ladderScalarLabel m i := by
  have h : (0 : ℤ) ≤ m.2 i := by positivity
  have h' : ∀ i : Fin 4, (1 : ℤ) ≤ (![2, 2, 1, 1] : Fin 4 → ℤ) i := by decide
  unfold ladderScalarLabel
  linarith [h' i]

private theorem ladderLineNu_re_pos (m : LadderMonomial) {l : ℂ} (hl : 0 ≤ l.re) (i : Fin 4) :
    0 < (lineNu rainbowFamily.w (ladderScalarLabel m) l i).re := by
  have hm : (1 : ℝ) ≤ ladderScalarLabel m i := by exact_mod_cast ladderScalarLabel_pos m i
  simp only [lineNu, add_re, intCast_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
  have hnon := mul_nonneg (Nat.cast_nonneg (α := ℝ) (rainbowFamily.w i)) hl
  linarith

private theorem ladderLineTerm_tendsto (d : ℂ) (hd : Irr d) (m : LadderMonomial) :
    Tendsto (fun l => ladderLineTerm d l m) (𝓝[≠] 0) (𝓝 (ladderScalarTerm d m)) := by
  have hi : Irr (d + 6) := by
    convert hd.add_two.add_two.add_two using 1
    ring
  have hΓ (i : Fin 4) :
      ContinuousAt (fun l => Gamma (lineNu rainbowFamily.w (ladderScalarLabel m) l i)) 0 := by
    have hr := ladderLineNu_re_pos m (l := 0) (by simp) i
    refine (continuousAt_Gamma _ ?_).comp (by unfold lineNu; fun_prop)
    intro k hk
    have h := congrArg re hk
    simp only [neg_re, natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow (i : Fin 4) : Gamma (lineNu rainbowFamily.w (ladderScalarLabel m) 0 i) =
      (((ladderScalarLabel m i - 1).toNat.factorial : ℕ) : ℂ) := by
    have hp := ladderScalarLabel_pos m i
    have hn : ((ladderScalarLabel m i - 1).toNat : ℤ) = ladderScalarLabel m i - 1 :=
      Int.toNat_of_nonneg (by omega)
    simp only [lineNu, mul_zero, add_zero]
    rw [← Gamma_nat_eq_factorial]
    congr 1
    exact_mod_cast (show ladderScalarLabel m i = ↑(ladderScalarLabel m i - 1).toNat + 1 by omega)
  have hc : ContinuousAt (fun l => ∏ i : Fin 4,
      Gamma (lineNu rainbowFamily.w (ladderScalarLabel m) l i)) 0 := by
    simp only [Fin.prod_univ_four]
    exact (((hΓ 0).mul (hΓ 1)).mul (hΓ 2)).mul (hΓ 3)
  have hL := ((tendsto_const_nhds (x := ladderMonomialCoeff d m)).mul (hc.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))).mul
      (rainbowFamily.tendsto_Iline (ladderScalarLabel m) hi)
  simpa only [ladderLineTerm, ladderScalarTerm, hpow] using hL

/-- The auxiliary line tends to the integer-label bare ladder sum. -/
theorem tendsto_ladderLineValue (d : ℂ) (hd : Irr d) :
    Tendsto (ladderLineValue d) (𝓝[≠] 0)
      (𝓝 ((ladderMonomialsNoPair.map (ladderScalarTerm d)).sum +
        (ladderMonomialsOnePair.map (ladderScalarTerm d)).sum)) := by
  exact (TwoLoopSESector.tendsto_list_sum _ (fun m _ => ladderLineTerm_tendsto d hd m)).add
    (TwoLoopSESector.tendsto_list_sum _ (fun m _ => ladderLineTerm_tendsto d hd m))

/-- The auxiliary line sum is meromorphic on the family continuation half-plane. -/
theorem meromorphicOn_ladderLineValue (d : ℂ) :
    MeromorphicOn (ladderLineValue d) halfPlane := by
  have hm (m : LadderMonomial) : MeromorphicOn (fun l => ladderLineTerm d l m) halfPlane := by
    intro l hl
    have hG (i : Fin 4) :
        MeromorphicAt (fun z => Gamma (lineNu rainbowFamily.w (ladderScalarLabel m) z i)) l :=
      (Meromorphic.Gamma _).comp_analyticAt (by unfold lineNu; fun_prop)
    exact ((MeromorphicAt.const _ _).fun_mul (MeromorphicAt.fun_prod fun i _ => hG i)).fun_mul
      (rainbowFamily.meromorphicOn_Iline (ladderScalarLabel m) (d + 6) l hl)
  have he (L : List LadderMonomial) :
      MeromorphicOn (fun l => (L.map (ladderLineTerm d l)).sum) halfPlane := by
    induction L with
    | nil => exact fun _ _ => MeromorphicAt.const _ _
    | cons m L ih =>
      intro z hz
      simpa only [List.map_cons, List.sum_cons] using (hm m z hz).fun_add (ih z hz)
  exact (he _).add (he _)

theorem ladderProjExponents {m : LadderMonomial} {j : ℕ}
    (hm : ∑ i, m.2 i = j + 4) (d l : ℂ) :
    let ν := lineNu rainbowFamily.w (ladderScalarLabel m) l
    let D := lineD rainbowFamily.h (d + 6) l
    rainbowLPFamily.projA ν D = j + 4 - d + 6 * l ∧
      rainbowLPFamily.projB ν D = 3 * d / 2 - 1 - j + 5 * l := by
  have h : ∑ i : Fin 4, (m.2 i : ℂ) = j + 4 := by exact_mod_cast hm
  have hs : ∑ i : Fin 4, ((ladderScalarLabel m i : ℤ) : ℂ) = j + 10 := by
    simp only [ladderScalarLabel, Int.cast_add, Int.cast_natCast, Finset.sum_add_distrib, h]
    rw [Fin.sum_univ_four]
    norm_num [Matrix.cons_val]
    ring
  have hw : ∑ i : Fin 4, (rainbowFamily.w i : ℂ) = 28 := by
    rw [rainbowFamily_direction.1, Fin.sum_univ_four]
    norm_num [Matrix.cons_val]
  simp only [FeynmanFamily.projA, FeynmanFamily.projB, lineNu, lineD, rainbowLPFamily,
    rainbowFamily_direction.2.1, Finset.sum_add_distrib, ← Finset.sum_mul, hs, hw]
  constructor <;> push_cast <;> ring

/-- Projective density for one label on the auxiliary line. -/
@[expose] noncomputable def ladderLineMonomial (d l : ℂ) (m : LadderMonomial)
    (z : Fin 4 → ℝ) : ℂ :=
  let ν := lineNu rainbowFamily.w (ladderScalarLabel m) l
  let D := lineD rainbowFamily.h (d + 6) l
  let a := rainbowLPFamily.projA ν D
  let b := rainbowLPFamily.projB ν D
  ladderMonomialCoeff d m * Gamma a * (∏ i, (z i : ℂ) ^ (ν i - 1)) *
    (MvPolynomial.eval z rainbowLPFamily.U : ℂ) ^ (-b) *
    (MvPolynomial.eval z rainbowLPFamily.F : ℂ) ^ (-a)

/-- A certified numerator monomial equals its projective integral in the common region. -/
theorem ladderLineTerm_eq_projective {m : LadderMonomial}
    (hm : rainbowLabelOK (ladderScalarLabel m) = true)
    {j : ℕ} (hj : j = 1 ∨ j = 2) (hdeg : ∑ i, m.2 i = j + 4)
    {d l : ℂ} (hd : |d.re - 4| < 1 / 4) (hl : 2 * |d.re - 4| < l.re) :
    IntegrableOn (fun y => ladderLineMonomial d l m (simplexPoint y)) (openSimplex 3) ∧
      ladderLineTerm d l m = ∫ y in openSimplex 3, ladderLineMonomial d l m (simplexPoint y) := by
  let ν := lineNu rainbowFamily.w (ladderScalarLabel m) l
  let D := lineD rainbowFamily.h (d + 6) l
  have h := ladderProjExponents hdeg d l
  have hl' : 0 ≤ l.re := le_of_lt (lt_of_le_of_lt (by positivity) hl)
  have ha : 0 < (rainbowLPFamily.projA ν D).re := by
    rw [h.1]
    simp only [add_re, sub_re, mul_re, natCast_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    obtain rfl | rfl := hj <;> norm_num <;> linarith [(abs_lt.mp hd).2]
  have hb : 0 < (rainbowLPFamily.projB ν D).re := by
    rw [h.2]
    simp only [add_re, sub_re, mul_re, natCast_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      div_ofNat_re]
    obtain rfl | rfl := hj <;> norm_num <;> linarith [(abs_lt.mp hd).1]
  have hconv := rainbowLPConvergent_shifted hm hl
  have hI := (LPChange.lpConvergent_iff_proj rainbowLPFamily ν D rainbowLPFamily_homogeneous
    rainbowLPFamily_U_pos rainbowLPFamily_F_pos ha hb).mp hconv
  have hpoint (y : Fin 3 → ℝ) : ladderLineMonomial d l m (simplexPoint y) =
      (ladderMonomialCoeff d m * Gamma (rainbowLPFamily.projA ν D)) *
        rainbowLPFamily.projIntegrand ν D y := by
    unfold ladderLineMonomial FeynmanFamily.projIntegrand
    dsimp only [ν, D]
    ring
  refine ⟨IntegrableOn.congr_fun (hI.const_mul _) (fun y _ => (hpoint y).symm)
    measurableSet_openSimplex, ?_⟩
  simp_rw [hpoint]
  rw [integral_const_mul, ladderLineTerm, rainbowIline_eq_projective hm hl,
    LPChange.integral_eq_proj rainbowLPFamily ν D rainbowLPFamily_homogeneous rainbowLPFamily_U_pos
      rainbowLPFamily_F_pos ha hb hconv]
  have hΓ : (∏ i : Fin 4, Gamma (ν i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Gamma_ne_zero_of_re_pos (ladderLineNu_re_pos m hl' i)
  change ladderMonomialCoeff d m * (∏ i, Gamma (ν i)) * _ = _
  field_simp

end QED.DimReg.LadderBridge
