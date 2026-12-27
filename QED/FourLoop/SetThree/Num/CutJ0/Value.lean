/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CutJ0.Reduction
public import QED.FourLoop.SetThree.Num.CutJ0.Target

/-!
# The bare density of `f3j` with the massive photon 0, modulo `(d - 4) ^ 6`

The bare density of the family times `exp (-(T * a 0))` has a value for all irrational `d > 0` and
all `T > 0`. This value, times the polynomial `q`, is a combination of the values of the masters, up
to `(d - 4) ^ 6` times an explicit combination of values. The variables of all polynomials are `T`
and `d - 4`. The values of the labels carry the sign `(-1) ^ (sum of the powers)` (`secVal`).
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)
open QED.ChainProof.SetECrossDom (bareRho)

namespace QED.FourLoop.SetThree.Num.CutJ0

/-- **The bare density in master integrals, modulo `(d - 4) ^ 6`.** The multipliers `v` do not
depend on `d` and `T`. -/
theorem hasVal_masters : ∃ v : ℕ → ℕ, ∀ d T : ℝ, 0 < d → Irr d → 0 < T →
    ∃ w : ℂ, HasVal (fun a : Fin 3 → ℝ => (Real.exp (-(T * a 0)) : ℂ) * bareRho d 9 a) w ∧
      q.eval (T : ℂ) (d - 4) 1 * w -
        (masters.map fun u => box.val u.2 (T : ℂ) (d - 4) 1 *
          secVal prob d T 21 (vec 9 u.1)).sum =
        ((d : ℂ) - 4) ^ 6 * cutRem box 9 codes (colsOf layers rest).toList q target v
          (secVal prob d T 21) (T : ℂ) (d - 4) 1 := by
  obtain ⟨v, hv⟩ := reduction
  refine ⟨v, fun d T hd hd' hT => ⟨_, hasVal_bareJ hd 0 ((fams 21 (by norm_num)).fine hd' hT), ?_⟩⟩
  have h := checkT_sound (good hd hd' hT) density_ok
  rw [evL_cons, evL_nil, tgLabels_cut rfl target_ok 1] at h
  rw [← hv d T hd hd' hT, ← h]
  simp

end QED.FourLoop.SetThree.Num.CutJ0
