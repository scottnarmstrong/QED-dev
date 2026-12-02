/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingVanishing
import QED.Polylog.ParamHPL

/-!
# Rational coefficients of the low-branch differential system

The pair table evaluates the derivatives of the differences of
the five pole positions. It is used to express the moving-word
system in terms of ordinary harmonic polylogarithms.
-/

public section

open Set Real Filter Topology

namespace QED.ThreeLoopD

open I2UlLetter

/-- Rational form of each coefficient in the neighboring-pole system. -/
@[expose] noncomputable def i2P2Ul_moveCoeff (t : ℝ) : I2UlLetter → I2UlLetter → ℝ
  | zero, left | left, zero | one, right | right, one => 1/(t*(1-t))
  | zero, mid | mid, zero => 2/(t*(1-t)*(1+t))
  | zero, right | right, zero | one, left | left, one => 1/(1-t)
  | one, mid | mid, one => 2*t/((1-t)*(1+t))
  | left, mid | mid, left => (t^2+1)/(t*(1-t)*(1+t))
  | left, right | right, left => 2/((1-t)*(1+t))
  | mid, right | right, mid => (t^2+4*t+1)/((1-t)*(1+t)*(t^2+t+1))
  | _, _ => 0

theorem i2P2Ul_movePair_zero (t : ℝ) : i2P2Ul_movePair t zero = (0,0) := rfl
theorem i2P2Ul_movePair_one (t : ℝ) : i2P2Ul_movePair t one = (1,0) := rfl

theorem i2P2Ul_pairCoeff_eq (a b : I2UlLetter) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    i2P2Ul_pairCoeff (i2P2Ul_movePair t a) (i2P2Ul_movePair t b) =
      i2P2Ul_moveCoeff t a b := by
  have hp := sub_pos.mpr ht.2
  have hq : 0 < 1+t := by linarith [ht.1]
  have hr : 0 < t^2+t+1 := by nlinarith [ht.1]
  have hs : 0 < 1+t+t^2 := by nlinarith [ht.1]
  by_cases hab : a = b
  · subst b
    cases a <;> simp [i2P2Ul_pairCoeff,i2P2Ul_moveCoeff]
  have h := sub_ne_zero.mpr (i2P2Ul_letter_ne hab ht)
  -- Clear the denominator in the pole difference before unfolding it.
  rw [i2P2Ul_pairCoeff]
  change (i2P2Ul_letterDeriv a t-i2P2Ul_letterDeriv b t)/
    (i2P2Ul_letter a t-i2P2Ul_letter b t) = _
  rw [div_eq_iff h]
  cases a <;> cases b <;> try exact (hab rfl).elim
  all_goals simp only [i2P2Ul_letter,i2P2Ul_letterDeriv,i2P2Ul_moveCoeff]
  all_goals (field_simp [ht.1.ne',hp.ne',hq.ne',hr.ne']; ring)
  all_goals (field_simp [hs.ne']; ring)

/-- A convergent moving word is fixed by its derivative and its parameter limit at one. -/
theorem i2P2Ul_moveG_eq_of_derivative {w : List I2UlLetter} (hw : w.headD zero ≠ one)
    (hm : i2P2Ul_moveFixed w = false) {F : ℝ → ℝ}
    (hF : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt F
      (i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (1,0) w) t 1) t)
    (hlim : Tendsto F (𝓝[<] 1) (𝓝 0)) :
    EqOn (fun t => i2P2Ul_moveG w t 1) F (Ioo 0 1) :=
  QED.Polylog.ParamHPL.eqOn_of_hasDerivAt_of_tendsto_right zero_lt_one
    (fun _ ht => hasDerivAt_i2P2Ul_moveG_end w hw ht) hF
    (tendsto_i2P2Ul_moveG_param_one_of_moving w hw hm) hlim

end QED.ThreeLoopD
