/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI2P2UlMovingDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Adjacent-letter differential of the moving hyperlogarithm

Deletion of a letter gives the difference of the logarithmic
derivatives of the two neighboring pole differences. Its angular
derivative telescopes to the differentiated primitive recursion.
-/

public section

open Set Real

namespace QED.ThreeLoopD

/-- Position and velocity of a pole. -/
@[expose] noncomputable def i2P2Ul_movePair (t : ℝ) (a : I2UlLetter) : ℝ × ℝ :=
  (i2P2Ul_letter a t,i2P2Ul_letterDeriv a t)

/-- Logarithmic derivative of the difference of two pole positions. -/
@[expose] noncomputable def i2P2Ul_pairCoeff (x y : ℝ × ℝ) : ℝ :=
  (x.2-y.2)/(x.1-y.1)

theorem i2P2Ul_pairCoeff_comm (x y : ℝ × ℝ) :
    i2P2Ul_pairCoeff x y = i2P2Ul_pairCoeff y x := by
  unfold i2P2Ul_pairCoeff
  rw [← neg_sub y.2 x.2, ← neg_sub y.1 x.1, neg_div_neg_eq]

/-- Neighboring differences and deletion words for the angular derivative formula. -/
@[expose] noncomputable def i2P2Ul_dropCoeffs (t : ℝ) (p : ℝ × ℝ) :
    List I2UlLetter → List (ℝ × List I2UlLetter)
  | [] => []
  | a::w =>
    let A := i2P2Ul_movePair t a
    let B := i2P2Ul_movePair t (w.headD .zero)
    (i2P2Ul_pairCoeff p A-i2P2Ul_pairCoeff A B,w) ::
      (i2P2Ul_dropCoeffs t A w).map (fun c => (c.1,a::c.2))

/-- Evaluate a list of coefficients and deletion words at an angular endpoint. -/
@[expose] noncomputable def i2P2Ul_moveComb :
    List (ℝ × List I2UlLetter) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c::cs, t, v => c.1*i2P2Ul_moveG c.2 t v+i2P2Ul_moveComb cs t v

@[simp] theorem i2P2Ul_moveComb_nil (t v : ℝ) : i2P2Ul_moveComb [] t v = 0 := rfl
@[simp] theorem i2P2Ul_moveComb_cons (c : ℝ × List I2UlLetter)
    (cs : List (ℝ × List I2UlLetter)) (t v : ℝ) :
    i2P2Ul_moveComb (c::cs) t v =
      c.1*i2P2Ul_moveG c.2 t v+i2P2Ul_moveComb cs t v := rfl

theorem hasDerivAt_i2P2Ul_moveComb_prepend (a : I2UlLetter)
    (cs : List (ℝ × List I2UlLetter)) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => i2P2Ul_moveComb (cs.map (fun c => (c.1,a::c.2))) t y)
      (i2P2Ul_moveKer a t v*i2P2Ul_moveComb cs t v) v := by
  induction cs with
  | nil =>
    simp only [List.map_nil,i2P2Ul_moveComb_nil,mul_zero]
    exact hasDerivAt_const _ _
  | cons c cs ih =>
    simp only [List.map_cons,i2P2Ul_moveComb_cons]
    refine (((hasDerivAt_i2P2Ul_moveG_upper a c.2 ht hv).const_mul c.1).add ih).congr_deriv ?_
    ring

private theorem i2P2Ul_pairCoeff_telescopes (a b : I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    let A := i2P2Ul_movePair t a
    let B := i2P2Ul_movePair t b
    (i2P2Ul_pairCoeff (v,0) A-i2P2Ul_pairCoeff A B)*i2P2Ul_moveKer b t v =
      i2P2Ul_moveKer a t v*(i2P2Ul_pairCoeff (v,0) B-i2P2Ul_pairCoeff A B) := by
  by_cases hab : a = b
  · subst b
    exact mul_comm _ _
  simp only [i2P2Ul_movePair,i2P2Ul_pairCoeff,i2P2Ul_moveKer,zero_sub]
  have h₀ : v-i2P2Ul_letter a t ≠ 0 := i2P2Ul_moveKer_ne ht hv
  have h₁ : v-i2P2Ul_letter b t ≠ 0 := i2P2Ul_moveKer_ne ht hv
  have h₂ : i2P2Ul_letter a t-i2P2Ul_letter b t ≠ 0 :=
    sub_ne_zero.mpr (i2P2Ul_letter_ne hab ht)
  field_simp [h₀,h₁,h₂]
  ring

private theorem hasDerivAt_i2P2Ul_pairCoeff_upper (a : I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => i2P2Ul_pairCoeff (y,0) (i2P2Ul_movePair t a))
      (i2P2Ul_moveKerDeriv a t v) v := by
  have d := ((hasDerivAt_id' v).sub_const (i2P2Ul_letter a t)).inv
    (i2P2Ul_moveKer_ne ht hv)
  have he := d.const_mul (-i2P2Ul_letterDeriv a t)
  have hD : -i2P2Ul_letterDeriv a t*(-1/(v-i2P2Ul_letter a t)^2) =
      i2P2Ul_moveKerDeriv a t v := by
    simp only [i2P2Ul_moveKerDeriv,i2P2Ul_moveKer,inv_pow, div_eq_mul_inv]
    ring
  simpa only [i2P2Ul_pairCoeff,i2P2Ul_movePair,zero_sub,div_eq_mul_inv,Pi.inv_apply] using
    he.congr_deriv hD

theorem hasDerivAt_i2P2Ul_drop_upper (a : I2UlLetter) (w : List I2UlLetter) {t v : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hw : i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (v,0) w) t v = i2P2Ul_moveT w t v) :
    HasDerivAt (fun y => i2P2Ul_moveComb (i2P2Ul_dropCoeffs t (y,0) (a::w)) t y)
      (i2P2Ul_moveKerDeriv a t v*i2P2Ul_moveG w t v+
        i2P2Ul_moveKer a t v*i2P2Ul_moveT w t v) v := by
  cases w with
  | nil =>
    simpa only [i2P2Ul_dropCoeffs,List.headD_nil,i2P2Ul_moveComb_cons,List.map_nil,
      i2P2Ul_moveComb_nil,i2P2Ul_moveG_nil,i2P2Ul_moveT_nil,mul_one,mul_zero,add_zero] using
      (hasDerivAt_i2P2Ul_pairCoeff_upper a ht hv).sub_const
        (i2P2Ul_pairCoeff (i2P2Ul_movePair t a) (i2P2Ul_movePair t .zero))
  | cons b w =>
    let A := i2P2Ul_movePair t a
    let B := i2P2Ul_movePair t b
    have d := (hasDerivAt_i2P2Ul_pairCoeff_upper a ht hv).sub_const (i2P2Ul_pairCoeff A B)
    have h := (d.mul (hasDerivAt_i2P2Ul_moveG_upper b w ht hv)).add
      (hasDerivAt_i2P2Ul_moveComb_prepend a (i2P2Ul_dropCoeffs t A (b::w)) ht hv)
    refine h.congr_deriv ?_
    change i2P2Ul_moveKerDeriv a t v*i2P2Ul_moveG (b::w) t v+
      (i2P2Ul_pairCoeff (v,0) A-i2P2Ul_pairCoeff A B)*
        (i2P2Ul_moveKer b t v*i2P2Ul_moveG w t v)+
        i2P2Ul_moveKer a t v*i2P2Ul_moveComb (i2P2Ul_dropCoeffs t A (b::w)) t v = _
    rw [← mul_assoc (i2P2Ul_pairCoeff (v,0) A-i2P2Ul_pairCoeff A B)]
    have he : (i2P2Ul_pairCoeff (v,0) A-i2P2Ul_pairCoeff A B)*i2P2Ul_moveKer b t v =
        i2P2Ul_moveKer a t v*(i2P2Ul_pairCoeff (v,0) B-i2P2Ul_pairCoeff A B) :=
      i2P2Ul_pairCoeff_telescopes a b ht hv
    rw [he, ← hw]
    simp only [i2P2Ul_dropCoeffs,i2P2Ul_moveComb_cons]
    change _ = _+i2P2Ul_moveKer a t v*((i2P2Ul_pairCoeff (v,0) B-
      i2P2Ul_pairCoeff B (i2P2Ul_movePair t (w.headD .zero)))*i2P2Ul_moveG w t v+
        i2P2Ul_moveComb ((i2P2Ul_dropCoeffs t B w).map (fun c => (c.1,b::c.2))) t v)
    dsimp only [B]
    ring

private theorem i2P2Ul_moveZero_head {w : List I2UlLetter} (hw : i2P2Ul_moveZero w = true) :
    w.headD .zero = .zero := by
  cases w with
  | nil => rfl
  | cons a w => simpa [i2P2Ul_moveZero,Bool.and_eq_true] using
      (show a = .zero ∧ i2P2Ul_moveZero w = true by
        simpa [i2P2Ul_moveZero,Bool.and_eq_true] using hw).1

theorem i2P2Ul_drop_zero_coeff (t : ℝ) (w : List I2UlLetter)
    (c : ℝ × List I2UlLetter) (hc : c ∈ i2P2Ul_dropCoeffs t (0,0) w)
    (hZ : i2P2Ul_moveZero c.2 = true) : c.1 = 0 := by
  induction w generalizing c with
  | nil => simp [i2P2Ul_dropCoeffs] at hc
  | cons a w ih =>
    rw [i2P2Ul_dropCoeffs, List.mem_cons] at hc
    rcases hc with rfl | hc
    · have hHd := i2P2Ul_moveZero_head hZ
      change i2P2Ul_pairCoeff (0,0) (i2P2Ul_movePair t a)-
        i2P2Ul_pairCoeff (i2P2Ul_movePair t a) (i2P2Ul_movePair t (w.headD .zero)) = 0
      rw [hHd, i2P2Ul_pairCoeff_comm (0,0), show i2P2Ul_movePair t .zero = (0,0) from rfl,
        sub_self]
    · rcases List.mem_map.1 hc with ⟨e,he,rfl⟩
      have hh : a = .zero ∧ i2P2Ul_moveZero e.2 = true := by
        simpa [i2P2Ul_moveZero,Bool.and_eq_true] using hZ
      obtain ⟨rfl,h⟩ := hh
      exact ih e he h

end QED.ThreeLoopD
