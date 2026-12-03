/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Val
public import QED.ThreeLoopD.SetDCertFullTarget0
public import QED.ThreeLoopD.SetDCertFullTarget1
public import QED.ThreeLoopD.SetDTraceDataCheck
import QED.DimReg.ThreeLoopVal8Zero
import QED.ThreeLoopD.SetDCertFullFace8Sym

/-!
# The completed set (d) target and its parent denominator

Adjoin the two labels omitted as scaleless in the comparison in
`QED/ThreeLoopD/SetDTraceDataCheck.lean`. They contribute zero to the continued
value, and each completed label is bounded componentwise by the same parent.
-/

public section

namespace QED.ThreeLoopD.SetDLift

open QED.Algebra.IBPCert
open QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)
open SetDCert (lbl)
open SetDCertFull (sdTarget sdMasters sdDen)

/-- The two scaleless summands of the completed set (d) target. -/
@[expose] def sdScaleless : LinComb := SetDTrace.pd1ScalelessRemainder

/-- Each completion term vanishes under the dimensionally continued value. -/
theorem val8_sdScaleless {d : ℂ} (hd : Irr d) :
    ∀ t ∈ sdScaleless, val8 (toVec lbl.nProp t.1) d = 0 := by
  intro t ht
  simp only [sdScaleless, SetDTrace.pd1ScalelessRemainder,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · refine val8_zero_of_sector hd (S := [0, 3, 4, 5, 8]) (by decide +kernel)
      _ ?_ (by decide +kernel)
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · refine val8_zero_of_sector hd (S := [2, 3, 4, 5, 8]) (by decide +kernel)
      _ ?_ (by decide +kernel)
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- The continued reduction for the completed numerator has the original master side. -/
theorem setD_reduction_val8_completed {d : ℂ} (hd : Irr d) :
    ((sdTarget ++ sdScaleless).map fun t => Poly.eval d t.2 * val8 (toVec lbl.nProp t.1) d).sum =
    (sdMasters.map fun m =>
      Poly.eval d m.2 / Poly.eval d sdDen * val8 (toVec lbl.nProp m.1) d).sum :=
  calc
    _ = (sdTarget.map fun t => Poly.eval d t.2 * val8 (toVec lbl.nProp t.1) d).sum := by
      rw [List.map_append, List.sum_append, add_eq_left]
      exact List.sum_eq_zero fun _ hz => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
        rw [val8_sdScaleless hd t ht, mul_zero]
    _ = _ := SetDCertFull.setD_reduction_val8 hd

/-- The common parent exponent vector in the order of the set (d) family. -/
@[expose] def sdParent : Fin 9 → ℤ := ![1, 1, 1, 1, 1, 2, 2, 2, 0]

private theorem sdCompleted_parent_check :
    (sdTarget ++ sdScaleless).all
      (fun t => (List.finRange 9).all fun i =>
        decide (toVec lbl.nProp t.1 i ≤ sdParent i)) = true := by
  decide +kernel

/-- The completed target can be lifted to the parent using nonnegative derivative orders. -/
theorem sdCompleted_le_parent :
    ∀ t ∈ sdTarget ++ sdScaleless, ∀ i, toVec lbl.nProp t.1 i ≤ sdParent i :=
  fun t ht i => of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp sdCompleted_parent_check t ht) i (List.mem_finRange i))

end QED.ThreeLoopD.SetDLift
