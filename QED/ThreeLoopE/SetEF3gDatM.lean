/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3gDatM0
public import QED.ThreeLoopE.SetEF3gDatM1
public import QED.ThreeLoopE.SetEF3gDatM2
public import QED.ThreeLoopE.SetEF3gDatM3
public import QED.ThreeLoopE.SetEF3gDatM4

/-!
# The data of f3g for Theorem R: all parts of the integrand and of the numerator

Generated, and then edited by hand (the namespace `Bare`): do not run the generator over this file.
-/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3g.R.Bare

open SetEGauss

/-- The parts of the integrand with the parts of the first numerator. -/
noncomputable def partsO : List (QED.ChainProof.SetDModel.DomPoly × NumL) := [
  (intg_0, nB_0), (intg_1, nB_1), (intg_2, nB_2), (intg_3, nB_3), (intg_4, nB_4), (intg_5, nB_5),
  (intg_6, nB_6), (intg_7, nB_7), (intg_8, nB_8), (intg_9, nB_9), (intg_10, nB_10),
  (intg_11, nB_11), (intg_12, nB_12), (intg_13, nB_13), (intg_14, nB_14), (intg_15, nB_15),
  (intg_16, nB_16), (intg_17, nB_17), (intg_18, nB_18), (intg_19, nB_19), (intg_20, nB_20),
  (intg_21, nB_21), (intg_22, nB_22), (intg_23, nB_23), (intg_24, nB_24), (intg_25, nB_25),
  (intg_26, nB_26), (intg_27, nB_27)]

theorem m_all : ∀ p ∈ partsO, mOK us tab 4 p.1 p.2 = true := by
  simp only [partsO, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨m_0, m_1, m_2, m_3, m_4, m_5, m_6, m_7, m_8, m_9, m_10, m_11, m_12, m_13, m_14, m_15, m_16,
    m_17, m_18, m_19, m_20, m_21, m_22, m_23, m_24, m_25, m_26, m_27⟩

/-- The integrand of the last part. -/
noncomputable def lastI : QED.ChainProof.SetDModel.DomPoly := intg_28

/-- The numerator of the last part, without the rows with differences of covariances. -/
noncomputable def lastN : NumL := nB_28

/-- All parts. -/
noncomputable def parts : List (QED.ChainProof.SetDModel.DomPoly × NumL) :=
  partsO ++ [(lastI, lastN)]

theorem m_last : mOKP us tab tabP 4 lastI (lastN ++ nS) = true := m_28

end QED.ThreeLoopE.SetEF3g.R.Bare
