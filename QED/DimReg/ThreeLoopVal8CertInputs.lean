/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8CertData
public import QED.DimReg.ThreeLoopVal8Zero

/-!
# IBP and scaleless inputs of the full set (d) certificate

At every irrational dimension, the eight-variable values satisfy the template
relations at the actual seeds and vanish at the labels of the local checker.
-/

public section

namespace QED.ThreeLoopD.SetDCertFull

open QED.Algebra.IBPCert QED.DimReg.ThreeLoop QED.ThreeLoopD.SetDCert
open QED.DimReg.TwoLoopSESector (Irr)

/-- The template holds for the continuation at every seed used by the full certificate. -/
theorem sdSeeds_ibpHoldsAt_val8 {d : ℂ} (hd : Irr d) :
    ∀ s ∈ sdSeeds, lbl.IBPHoldsAt val8 d s.1 s.2.1 (toVec lbl.nProp s.2.2) := by
  intro s hs
  obtain ⟨hi, hj⟩ := sdSeeds_lt s hs
  exact ibpHoldsAt_val8 hd hi hj _ (sdSeeds_face8 s hs)

/-- Every scaleless label used by the full certificate has continued value zero. -/
theorem sdZeros_val8 {d : ℂ} (hd : Irr d) :
    ∀ z ∈ sdZeros, val8 (toVec lbl.nProp z) d = 0 := by
  intro z hz
  obtain ⟨S, hS, hν⟩ := sdZeros_sector z hz
  exact val8_zero_of_sector hd hS _ hν (sdZeros_face8 z hz)

end QED.ThreeLoopD.SetDCertFull
