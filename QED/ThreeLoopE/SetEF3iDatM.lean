/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3iDatM0
public import QED.ThreeLoopE.SetEF3iDatM1
public import QED.ThreeLoopE.SetEF3iDatM2
public import QED.ThreeLoopE.SetEF3iDatM3
public import QED.ThreeLoopE.SetEF3iDatM4
public import QED.ThreeLoopE.SetEF3iDatM5
public import QED.ThreeLoopE.SetEF3iDatM6
public import QED.ThreeLoopE.SetEF3iDatM7

/-! # The data of f3i for Theorem R: all parts of the integrand and of the numerator (generated) -/

@[expose] public section

namespace QED.ThreeLoopE.SetEF3i.R

open SetEGauss

/-- The parts of the integrand with the parts of the first numerator. -/
noncomputable def parts : List (QED.ChainProof.SetDModel.DomPoly × NumL) := [
  (intg_0, n0_0), (intg_1, n0_1), (intg_2, n0_2), (intg_3, n0_3), (intg_4, n0_4), (intg_5, n0_5),
  (intg_6, n0_6), (intg_7, n0_7), (intg_8, n0_8), (intg_9, n0_9), (intg_10, n0_10),
  (intg_11, n0_11), (intg_12, n0_12), (intg_13, n0_13), (intg_14, n0_14), (intg_15, n0_15),
  (intg_16, n0_16), (intg_17, n0_17), (intg_18, n0_18), (intg_19, n0_19), (intg_20, n0_20),
  (intg_21, n0_21), (intg_22, n0_22), (intg_23, n0_23), (intg_24, n0_24), (intg_25, n0_25),
  (intg_26, n0_26), (intg_27, n0_27), (intg_28, n0_28), (intg_29, n0_29), (intg_30, n0_30),
  (intg_31, n0_31), (intg_32, n0_32), (intg_33, n0_33), (intg_34, n0_34), (intg_35, n0_35),
  (intg_36, n0_36), (intg_37, n0_37), (intg_38, n0_38), (intg_39, n0_39), (intg_40, n0_40),
  (intg_41, n0_41), (intg_42, n0_42), (intg_43, n0_43), (intg_44, n0_44), (intg_45, n0_45),
  (intg_46, n0_46), (intg_47, n0_47), (intg_48, n0_48), (intg_49, n0_49), (intg_50, n0_50),
  (intg_51, n0_51), (intg_52, n0_52), (intg_53, n0_53), (intg_54, n0_54), (intg_55, n0_55),
  (intg_56, n0_56), (intg_57, n0_57), (intg_58, n0_58)]

theorem m_all : ∀ p ∈ parts, mOK us tab 2 p.1 p.2 = true := by
  simp only [parts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨m_0, m_1, m_2, m_3, m_4, m_5, m_6, m_7, m_8, m_9, m_10, m_11, m_12, m_13, m_14, m_15, m_16,
    m_17, m_18, m_19, m_20, m_21, m_22, m_23, m_24, m_25, m_26, m_27, m_28, m_29, m_30, m_31,
    m_32, m_33, m_34, m_35, m_36, m_37, m_38, m_39, m_40, m_41, m_42, m_43, m_44, m_45, m_46,
    m_47, m_48, m_49, m_50, m_51, m_52, m_53, m_54, m_55, m_56, m_57, m_58⟩

end QED.ThreeLoopE.SetEF3i.R
