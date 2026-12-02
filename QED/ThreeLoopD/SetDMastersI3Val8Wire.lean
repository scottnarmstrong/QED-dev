/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI3Val8Cert
public import QED.ThreeLoopD.SetDMastersI3Wire

/-!
# The dotted I3 relation in LR96 normalization

The per-loop factor `π^ε` cancels against the matching factor in `C(ε)`.
The remaining common normalization is the cube of `Γ(1+ε)`. The cleared
identity here applies to the actual dimensionally continued values at the
six labels used by the dotted relation.
-/

@[expose] public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopD

open SetDCert (lbl)
open SetDCertI3

/-- The continued value with the common normalization used by the Laurent coefficients. -/
noncomputable def setDVal8Normalized (n : List ℤ) (ε : ℂ) : ℂ :=
  val8 (toVec 9 n) (4 - 2 * ε) / Gamma (1 + ε) ^ 3

/-- The dotted identity for the normalized continued values at an irrational dimension. -/
theorem i3Rel_val8Normalized_at (ε : ℂ) (hd : Irr (4 - 2 * ε)) :
    16 * (1 - 2 * ε) ^ 2 * (1 - 3 * ε) * setDVal8Normalized sdM3.1 ε =
      -32 * (1 - 2 * ε) ^ 2 * setDVal8Normalized sdTarget_0.head!.1 ε +
        4 * (1 - ε) * (2 - 3 * ε) * (1 - 2 * ε) *
          (setDVal8Normalized sdM13.1 ε - setDVal8Normalized sdM14.1 ε) -
        (3 - 4 * ε) * (2 - 3 * ε) * (1 - 2 * ε) * setDVal8Normalized sdM12.1 ε +
        2 * (1 - ε) ^ 3 * setDVal8Normalized sdM18.1 ε := by
  let d : ℂ := 4 - 2 * ε
  have hq : Poly.eval d sdDen ≠ 0 := sdDen_I3_ne_of_irr hd
  have h := i3_reduction_val8 hd
  change (sdTarget.map fun t => Poly.eval d t.2 * val8 (toVec 9 t.1) d).sum =
    (sdMasters.map fun m =>
      Poly.eval d m.2 / Poly.eval d sdDen * val8 (toVec 9 m.1) d).sum at h
  simp only [sdTarget, sdTarget_0, sdMasters, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Poly.eval_cons, Poly.eval_nil, mul_zero] at h
  have h' := congrArg (fun z => z * Poly.eval d sdDen) h
  simp only [add_mul, mul_right_comm (_ / _) _ (Poly.eval _ sdDen),
    div_mul_cancel₀ _ hq] at h'
  apply mul_right_cancel₀ hq
  simp only [setDVal8Normalized, sdTarget_0, List.head!_cons, sdM3, sdM12, sdM13, sdM14,
    sdM18, sdDen, Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero] at h' ⊢
  simp only [d] at h' ⊢
  push_cast at h' ⊢
  linear_combination 32 * (1 - 2 * ε) ^ 2 / Gamma (1 + ε)^3 * h'

end QED.ThreeLoopD
