/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDCertFamily
public import QED.ThreeLoopD.SetDCertFullTarget0
public import QED.ThreeLoopD.SetDTraceData123
public import QED.ThreeLoopD.SetDTraceData132
public import QED.ThreeLoopD.SetDTraceData213
public import QED.ThreeLoopD.SetDTraceData231
public import QED.ThreeLoopD.SetDTraceData312
public import QED.ThreeLoopD.SetDTraceData321

/-! # Dimension-four comparison of the PD1 projector data

The replay of the PD1 FORM calculation is compared in family labels with the
input of `QED.ThreeLoopD.SetDCertFull.setD_reduction_at`. The two nonzero
discarded coefficients are in declared scaleless sectors of
`QED/ThreeLoopD/SetDCertFamily.lean`.
-/

public section

namespace QED.ThreeLoopD.SetDTrace

open QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector
open QED.ThreeLoopD.SetDCert QED.ThreeLoopD.SetDCertFull

/-- Assemble the six orderings in one comparison block. -/
@[expose] def pd1FourBlock (b : Nat) : LinComb :=
  LinComb.sumTree 3
    [pd1Four123 b, pd1Four132 b, pd1Four213 b, pd1Four231 b, pd1Four312 b, pd1Four321 b]

private def atFour (l : LinComb) : LinComb :=
  l.map fun t => (t.1, [Poly.eval (4 : ℤ) t.2])

/-- The nonzero terms of the raw dimension-four PD1 data absent from the certificate. -/
@[expose] def pd1ScalelessRemainder : LinComb :=
  [([0, 1, 1, 0, 0, 0, 2, 2, 0], [.negSucc 255]),
   ([1, 1, 0, 0, 0, 0, 2, 2, 0], [.negSucc 255])]

private theorem pd1_block_zero :
    pd1FourBlock 0 = LinComb.ofTerms (atFour sdTarget_0 ++ pd1ScalelessRemainder) := by
  decide +kernel

private theorem pd1_block_1 :
    pd1FourBlock 1 = LinComb.ofTerms (atFour sdTarget_1) := by decide +kernel

private theorem pd1_block_2 :
    pd1FourBlock 2 = LinComb.ofTerms (atFour sdTarget_2) := by decide +kernel

private theorem pd1_block_3 :
    pd1FourBlock 3 = LinComb.ofTerms (atFour sdTarget_3) := by decide +kernel

private theorem pd1_block_4 :
    pd1FourBlock 4 = LinComb.ofTerms (atFour sdTarget_4) := by decide +kernel

private theorem pd1_block_5 :
    pd1FourBlock 5 = LinComb.ofTerms (atFour sdTarget_5) := by decide +kernel

private theorem pd1_block_6 :
    pd1FourBlock 6 = LinComb.ofTerms (atFour sdTarget_6) := by decide +kernel

private theorem pd1_block_7 :
    pd1FourBlock 7 = LinComb.ofTerms (atFour sdTarget_7) := by decide +kernel

private theorem pd1_block_8 :
    pd1FourBlock 8 = LinComb.ofTerms (atFour sdTarget_8) := by decide +kernel

private theorem pd1_block_9 :
    pd1FourBlock 9 = LinComb.ofTerms (atFour sdTarget_9) := by decide +kernel

private theorem poly_eval_four_cast {K : Type*} [CommRing K] (p : Poly) :
    (↑(Poly.eval (4 : ℤ) p) : K) = Poly.eval (4 : K) p := by
  induction p with
  | nil => simp
  | cons a p ih => simp [Poly.eval_cons, ih]

private theorem eval_atFour {K : Type*} [CommRing K] (J : List ℤ → K) (l : LinComb) :
    LinComb.eval J 4 (atFour l) = LinComb.eval J 4 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Poly.eval (4 : K) [Poly.eval (4 : ℤ) a.2] * J a.1 +
      LinComb.eval J 4 (atFour l) = _
    simp only [Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero, poly_eval_four_cast,
      LinComb.eval_cons, ih]

private theorem eval_concat {K : Type*} [CommRing K] (J : List ℤ → K)
    (l m : LinComb) :
    LinComb.eval J 4 (l ++ m) = LinComb.eval J 4 l + LinComb.eval J 4 m := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, LinComb.eval_cons, ih, add_assoc]

private theorem eval_rApp_four {K : Type*} [CommRing K] (J : List ℤ → K) (l m : LinComb) :
    LinComb.eval J 4 (rApp l m) = LinComb.eval J 4 l + LinComb.eval J 4 m := by
  induction l with
  | nil => simp [rApp]
  | cons a l ih =>
    change Poly.eval (4 : K) a.2 * J a.1 + LinComb.eval J 4 (rApp l m) = _
    rw [LinComb.eval_cons, ih, add_assoc]

/-- The six-order replay agrees with the certificate up to two explicit scaleless terms. -/
theorem pd1_trace_data_four {K : Type*} [CommRing K] (J : List ℤ → K) :
    (List.range 10 |>.map (fun b => LinComb.eval J 4 (pd1FourBlock b))).sum =
      LinComb.eval J 4 sdTarget + LinComb.eval J 4 pd1ScalelessRemainder := by
  change LinComb.eval J 4 (pd1FourBlock 0) +
    (LinComb.eval J 4 (pd1FourBlock 1) + (LinComb.eval J 4 (pd1FourBlock 2) +
    (LinComb.eval J 4 (pd1FourBlock 3) + (LinComb.eval J 4 (pd1FourBlock 4) +
    (LinComb.eval J 4 (pd1FourBlock 5) + (LinComb.eval J 4 (pd1FourBlock 6) +
    (LinComb.eval J 4 (pd1FourBlock 7) + (LinComb.eval J 4 (pd1FourBlock 8) +
    (LinComb.eval J 4 (pd1FourBlock 9) + 0))))))))) = _
  simp only [pd1_block_zero, pd1_block_1, pd1_block_2, pd1_block_3, pd1_block_4,
    pd1_block_5, pd1_block_6, pd1_block_7, pd1_block_8, pd1_block_9, LinComb.eval_ofTerms,
    eval_concat, eval_atFour, sdTarget, eval_rApp_four, add_zero]
  ac_rfl

/-- The dimension-four PD1 data and the certificate give equal evaluations on families
vanishing on the declared scaleless sectors. -/
theorem pd1_trace_data_four_mod_scaleless {K : Type*} [Field K]
    (I : (Fin lbl.nProp → ℤ) → K → K) (hz : lbl.ZeroSectors I 4) :
    (List.range 10 |>.map (fun b =>
      LinComb.eval (fun l => I (toVec lbl.nProp l) 4) 4 (pd1FourBlock b))).sum =
      LinComb.eval (fun l => I (toVec lbl.nProp l) 4) 4 sdTarget := by
  have h₁ := zeroPred_sound lbl I 4 hz [0, 1, 1, 0, 0, 0, 2, 2, 0] (by decide +kernel)
  have h₂ := zeroPred_sound lbl I 4 hz [1, 1, 0, 0, 0, 0, 2, 2, 0] (by decide +kernel)
  rw [pd1_trace_data_four]
  simp [pd1ScalelessRemainder, h₁, h₂]

end QED.ThreeLoopD.SetDTrace

end
