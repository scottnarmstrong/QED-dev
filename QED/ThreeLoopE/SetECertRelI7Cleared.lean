/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetECertRelI7
public import QED.ThreeLoopE.SetECertRelI7Statement
import Mathlib.Tactic.LinearCombination

/-!
# The dotted `I7` certificate in the Laurent variable

We substitute `d = 4 - 2 * ε` in the checked reduction and clear the denominators.
-/

public section

namespace QED.ThreeLoopE

open Filter Topology QED.Algebra.IBPCert SetECert

/-- The cleared dotted `I7` relation at a dimension covered by the certificate. -/
theorem f3cRelI7_cleared_at (I : (Fin f3c.nProp → ℤ) → ℂ → ℂ) (ε : ℂ)
    (hI : f3c.IBPHolds I (4 - 2 * ε)) (hz : f3c.ZeroSectors I (4 - 2 * ε))
    (hs : ∀ e ∈ f3cRelI7Syms, f3c.SymHoldsAt I (4 - 2 * ε) e.1 e.2.1)
    (hq : Poly.eval (4 - 2 * ε) f3cRelI7Den ≠ 0) : F3cRelI7At I ε := by
  have h := f3cRelI7_reduction_at I (4 - 2 * ε) hI hz hs hq
  simp only [f3cRelI7Target, f3cRelI7Target_0, f3cRelI7Masters,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Poly.eval_cons, Poly.eval_nil,
    mul_zero, add_zero] at h
  have h' := congrArg (fun z => z * Poly.eval (4 - 2 * ε) f3cRelI7Den) h
  simp only [add_mul, mul_right_comm (_ / _) _ (Poly.eval _ f3cRelI7Den),
    div_mul_cancel₀ _ hq] at h'
  unfold F3cRelI7At
  apply mul_right_cancel₀ hq
  simp only [f3cDotI7, f3cLRI7, f3cLRI10, f3cLRI16, f3cLRI14, f3cLRI12, f3cLRI18]
  simp only [f3cRelI7Den, Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero] at h' ⊢
  push_cast at h' ⊢
  linear_combination ((3 * ε - 1) * (4 * ε - 1)^2 * (1536 * ε - 768)) * h'

/-- The common denominator is nonzero on a punctured neighborhood of `ε = 0`. -/
theorem eventually_f3cRelI7_den_ne :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Poly.eval (4 - 2 * ε) f3cRelI7Den ≠ 0 := by
  let g (ε : ℂ) := -6144 * (2 * ε - 3) * (2 * ε - 1)^2 * (3 * ε - 1) *
    (4 * ε - 3) * (4 * ε - 1)^2 * (8 * ε - 7)
  have hfactor (ε : ℂ) : Poly.eval (4 - 2 * ε) f3cRelI7Den = ε * g ε := by
    simp only [f3cRelI7Den, Poly.eval_cons, Poly.eval_nil, mul_zero, add_zero, g]
    push_cast
    ring
  have hcont : ContinuousAt g 0 := by unfold g; fun_prop
  have hne : ∀ᶠ ε in 𝓝 (0 : ℂ), g ε ≠ 0 := hcont.eventually_ne (by norm_num [g])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne] with ε hε hg
  rw [hfactor]
  exact mul_ne_zero hε hg

end QED.ThreeLoopE
