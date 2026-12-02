/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlLowCapHPL
import QED.ThreeLoopD.SetDMastersI2P2UlMovingShuffle
import QED.ThreeLoopD.SetDMastersI2P2UlMovingEnd
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lower angular moment as a finite combination of moving words

The lower weight is quadratic in the affine logarithms apart from
the residual dilogarithm. Shuffle the quadratic terms and integrate
by prefixing the left letter.
-/

public section

open Set Real MeasureTheory QED.Polylog

namespace QED.ThreeLoopD

open I2UlLetter (left mid right)

/-- Coefficients of the angular integrand before prefixing the left letter. -/
@[expose] noncomputable def i2P2Ul_lowFWords (t : ℝ) : List (ℝ × List I2UlLetter) :=
  let Q := log (i2P2Ul_lowQ t)
  let B0 := log (i2P2Ul_lowR t)
  let C0 := log (i2P2Ul_lowL t)
  let L0 := log (i2P2Ul_lowWidth t^2/i2P2Ul_lowL t)
  [(((-1*(π^2/6)) + (-2*L0) + (3*B0) + (3*C0) + (-1/2*L0^2) + (1/4*B0^2) + (1/4*C0^2) +
  (1/2*B0*L0) + (1/2*C0*L0) + (-1*B0*C0) + (-1*L0*Q) + (2*B0*Q) + (2*C0*Q)), []), ((-2 + (1/2*B0)
  + (1/2*C0) + (-1*L0) + (-1*Q)), [I2UlLetter.zero]), ((-2 + (1/2*B0) + (1/2*C0) + (-1*L0) +
  (-1*Q)), [I2UlLetter.one]), ((-1 + (1/2*B0) + (-1*C0) + (-2*Q) + (3/2*L0)), [left]), ((3 +
  (1/2*C0) + (-1*B0) + (3*Q) + (-1/2*L0)), [mid]), ((3 + (1/2*B0) + (-1*C0) + (3*Q) + (-1/2*L0)),
  [right]), (-1, [I2UlLetter.zero, I2UlLetter.zero]), (-1, [I2UlLetter.zero, I2UlLetter.one]),
  (1/2, [I2UlLetter.zero, left]), (1/2, [I2UlLetter.zero, mid]), (1/2, [I2UlLetter.zero, right]),
  (-1, [I2UlLetter.one, I2UlLetter.zero]), (-1, [I2UlLetter.one, I2UlLetter.one]), (1/2,
  [I2UlLetter.one, left]), (1/2, [I2UlLetter.one, mid]), (1/2, [I2UlLetter.one, right]), (3/2,
  [left, I2UlLetter.zero]), (3/2, [left, I2UlLetter.one]), (1/2, [left, left]), (-2, [left, mid]),
  (-1/2, [left, right]), (-1/2, [mid, I2UlLetter.zero]), (-1/2, [mid, I2UlLetter.one]), (-1, [mid,
  left]), (3/2, [mid, mid]), (-1/2, [right, I2UlLetter.zero]), (-1/2, [right, I2UlLetter.one]),
  (1/2, [right, left]), (3/2, [right, right])]

private theorem i2P2Ul_lowFWords_eval {t v : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_lowWeightLog (i2P2Ul_lowU t v) (i2P2Ul_lowP t v) =
      i2P2Ul_moveComb (i2P2Ul_lowFWords t) t v := by
  let Q := log (i2P2Ul_lowQ t)
  let B0 := log (i2P2Ul_lowR t)
  let C0 := log (i2P2Ul_lowL t)
  let L0 := log (i2P2Ul_lowWidth t^2/i2P2Ul_lowL t)
  obtain ⟨eqQ,eqB,eqC,eqR⟩ := i2P2Ul_low_affine_logs ht hv
  have eqP : i2P2Ul_lowU t v*i2P2Ul_lowP t v = i2P2Ul_lowQ t :=
    mul_div_cancel₀ _ (i2P2Ul_low_affine_positive ht hv).1.ne'
  have e : Li₂ (i2P2Ul_lowCapArg t v) =
      -(-(π^2/6)+i2P2Ul_moveComb (i2P2Ul_movePrepend left (i2P2Ul_lowDiffWords t)) t v-
          i2P2Ul_moveComb (i2P2Ul_movePrepend mid (i2P2Ul_lowDiffWords t)) t v-
          i2P2Ul_moveComb (i2P2Ul_movePrepend right (i2P2Ul_lowDiffWords t)) t v) := by
    have ee := i2P2Ul_lowCap_eq_words ht hv
    linarith
  unfold i2P2Ul_lowWeightLog
  dsimp only
  rw [eqQ,eqB,eqC]
  change _ = i2P2Ul_moveComb (i2P2Ul_lowFWords t) t v
  have he : 1-i2P2Ul_lowU t v-i2P2Ul_lowP t v = i2P2Ul_lowResidual t v := rfl
  rw [he,eqR,eqP,← i2P2Ul_lowCapArg,e]
  have h00 := i2P2Ul_moveG_shuffle_single I2UlLetter.zero I2UlLetter.zero ht hv
  have h01 := i2P2Ul_moveG_shuffle_single I2UlLetter.zero I2UlLetter.one ht hv
  have h0a := i2P2Ul_moveG_shuffle_single I2UlLetter.zero left ht hv
  have h0b := i2P2Ul_moveG_shuffle_single I2UlLetter.zero mid ht hv
  have h0c := i2P2Ul_moveG_shuffle_single I2UlLetter.zero right ht hv
  have h11 := i2P2Ul_moveG_shuffle_single I2UlLetter.one I2UlLetter.one ht hv
  have h1a := i2P2Ul_moveG_shuffle_single I2UlLetter.one left ht hv
  have h1b := i2P2Ul_moveG_shuffle_single I2UlLetter.one mid ht hv
  have h1c := i2P2Ul_moveG_shuffle_single I2UlLetter.one right ht hv
  have haa := i2P2Ul_moveG_shuffle_single left left ht hv
  have hab := i2P2Ul_moveG_shuffle_single left mid ht hv
  have hac := i2P2Ul_moveG_shuffle_single left right ht hv
  have hbb := i2P2Ul_moveG_shuffle_single mid mid ht hv
  have hbc := i2P2Ul_moveG_shuffle_single mid right ht hv
  have hcc := i2P2Ul_moveG_shuffle_single right right ht hv
  norm_num [i2P2Ul_lowFWords,i2P2Ul_lowDiffWords,i2P2Ul_movePrepend,
    i2P2Ul_moveComb_cons,i2P2Ul_moveComb_nil,i2P2Ul_moveG_nil]
  linear_combination (-1/2)*h00 + (-1)*h01 + (1/2)*h0a + (1/2)*h0b + (1/2)*h0c + (-1/2)*h11 +
  (1/2)*h1a + (1/2)*h1b + (1/2)*h1c + (1/4)*haa + (-1)*hab + (1/2)*hac + (1/4)*hbb + (-1)*hbc +
  (1/4)*hcc

private theorem integral_i2P2Ul_moveComb_prepend {a : I2UlLetter}
    (h0 : a ≠ .zero) (h1 : a ≠ .one) (cs : List (ℝ × List I2UlLetter))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun v => i2P2Ul_moveKer a t v*i2P2Ul_moveComb cs t v) (Ioo 0 1) ∧
    (∫ v in Ioo (0:ℝ) 1, i2P2Ul_moveKer a t v*i2P2Ul_moveComb cs t v) =
      i2P2Ul_moveComb (i2P2Ul_movePrepend a cs) t 1 := by
  induction cs with
  | nil => simp [i2P2Ul_movePrepend]
  | cons c cs ih =>
    let f (v : ℝ) := i2P2Ul_moveKer a t v*i2P2Ul_moveG c.2 t v
    let g (v : ℝ) := i2P2Ul_moveKer a t v*i2P2Ul_moveComb cs t v
    have hz : i2P2Ul_moveZero (a::c.2) = false := by simp [i2P2Ul_moveZero,h0]
    have hi : IntegrableOn f (Ioo 0 1) := (integrableOn_i2P2Ul_move_full h1 c.2 hz ht).1
    have hG : IntegrableOn g (Ioo 0 1) := ih.1
    have h : (fun v => i2P2Ul_moveKer a t v*i2P2Ul_moveComb (c::cs) t v) =
        fun v => c.1*f v+g v := by
      funext v
      simp only [i2P2Ul_moveComb_cons,f,g]
      ring
    rw [h]
    refine ⟨(hi.const_mul _).add hG,?_⟩
    rw [integral_add (hi.const_mul _) hG,integral_const_mul,show (∫ v in Ioo (0:ℝ) 1, g v) =
      i2P2Ul_moveComb (i2P2Ul_movePrepend a cs) t 1 from ih.2]
    simp only [i2P2Ul_movePrepend,List.map_cons,i2P2Ul_moveComb_cons]
    rw [i2P2Ul_moveG_cons_of_false hz]

theorem i2P2Ul_lowF_words {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_lowF t = i2P2Ul_moveComb (i2P2Ul_movePrepend .left (i2P2Ul_lowFWords t)) t 1 := by
  rw [i2P2Ul_lowF_affine ht]
  trans (∫ v in Ioo (0:ℝ) 1, i2P2Ul_moveKer .left t v*i2P2Ul_moveComb (i2P2Ul_lowFWords t) t v)
  · exact setIntegral_congr_fun measurableSet_Ioo fun v hv =>
      congrArg (i2P2Ul_moveKer .left t v*·) (i2P2Ul_lowFWords_eval ht hv)
  · exact (integral_i2P2Ul_moveComb_prepend (by decide) (by decide) _ ht).2

end QED.ThreeLoopD
