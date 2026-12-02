/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDCertI3
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The dotted set (d) certificate in the Laurent expansion variable

The Euclidean reduction in `QED/ThreeLoopD/SetDCertI3.lean` gives the polynomial
coefficients of `QED/ThreeLoopD/SetDMastersI3Wire.lean` at `d = 4 - 2ε`.
The certificate applies to families satisfying the IBP, scaleless-sector and
symmetry relations. A common normalization can be applied to all its values.
-/

public section

namespace QED.ThreeLoopD

open QED.Algebra.IBPCert SetDCert SetDCertI3

/-- The cleared identity at one dimension for a Euclidean family satisfying the certificate. -/
theorem i3_cert_cleared_at (I : (Fin lbl.nProp → ℤ) → ℂ → ℂ) (ε : ℂ)
    (hI : lbl.IBPHolds I (4 - 2 * ε)) (hz : lbl.ZeroSectors I (4 - 2 * ε))
    (hs : ∀ e ∈ sdSyms, lbl.SymHoldsAt I (4 - 2 * ε) e.1 e.2.1)
    (hq : Poly.eval (4 - 2 * ε) sdDen ≠ 0) :
    16 * (1 - 2 * ε) ^ 2 * (1 - 3 * ε) * I (toVec lbl.nProp sdM3.1) (4 - 2 * ε) =
      -32 * (1 - 2 * ε) ^ 2 * I (toVec lbl.nProp sdTarget_0.head!.1) (4 - 2 * ε) +
        4 * (1 - ε) * (2 - 3 * ε) * (1 - 2 * ε) *
          (I (toVec lbl.nProp sdM13.1) (4 - 2 * ε) -
            I (toVec lbl.nProp sdM14.1) (4 - 2 * ε)) -
        (3 - 4 * ε) * (2 - 3 * ε) * (1 - 2 * ε) * I (toVec lbl.nProp sdM12.1) (4 - 2 * ε) +
        2 * (1 - ε) ^ 3 * I (toVec lbl.nProp sdM18.1) (4 - 2 * ε) := by
  have h := i3_reduction_at I (4 - 2 * ε) hI hz hs hq
  simp only [sdTarget, sdTarget_0, sdMasters, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Poly.eval_cons, Poly.eval_nil, mul_zero] at h
  have h' := congrArg (fun z => z * Poly.eval (4 - 2 * ε) sdDen) h
  simp only [add_mul, mul_right_comm (_ / _) _ (Poly.eval _ sdDen),
    div_mul_cancel₀ _ hq] at h'
  apply mul_right_cancel₀ hq
  simp only [sdTarget_0, List.head!_cons, sdM3, sdM12, sdM13, sdM14, sdM18, sdDen,
    Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero] at h' ⊢
  push_cast at h' ⊢
  linear_combination 32 * (1 - 2 * ε) ^ 2 * h'

open Filter Topology

/-- The excluded dimensions of the certificate omit a punctured neighborhood of `ε = 0`. -/
theorem eventually_i3_cert_den_ne :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Poly.eval (4 - 2 * ε) sdDen ≠ 0 := by
  have hfactor (ε : ℂ) : Poly.eval (4 - 2 * ε) sdDen =
      ε ^ 2 * (4096 * (1 - 2 * ε) ^ 2 * (4 * ε - 3) * (4 * ε - 1)) := by
    simp only [sdDen, Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero]
    push_cast
    ring
  have hcont : ContinuousAt (fun ε : ℂ =>
      4096 * (1 - 2 * ε) ^ 2 * (4 * ε - 3) * (4 * ε - 1)) 0 := by fun_prop
  have hnonzero : ∀ᶠ ε in 𝓝 (0 : ℂ),
      4096 * (1 - 2 * ε) ^ 2 * (4 * ε - 3) * (4 * ε - 1) ≠ 0 :=
    hcont.eventually_ne (by norm_num)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnonzero] with ε hε hq
  rw [hfactor]
  exact mul_ne_zero (pow_ne_zero _ hε) hq

end QED.ThreeLoopD
