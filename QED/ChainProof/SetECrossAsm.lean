/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECrossDom
public import QED.ThreeLoopE.SetEBridgeValues
public import QED.ThreeLoopE.SetEF3cJBridge
import QED.ThreeLoopE.SetEF3cJMasters
import QED.ThreeLoopE.SetEF3cJNum
import QED.ThreeLoopE.SetEI1Label
import QED.ThreeLoopE.SetEI4Families
import QED.ThreeLoopE.SetEF3aBridge
import QED.ThreeLoopE.SetEF3bBridge
import QED.ThreeLoopE.SetEF3dBridge
import QED.ThreeLoopE.SetEF3gBridge
import QED.ThreeLoopE.SetEF3hTarget
import QED.ThreeLoopE.SetEF3iBridge
import QED.ThreeLoopE.SetEF3jBridge

/-!
# Set (e): the assembly of the ten families

The data `crossDr` of the comparison of the two schemes, with the value `setETargetValue` of `f3cJ`
for f3c, sum to the combination of the physical masters, up to the factor
`setENorm ε = (4 π) ^ (3 ε) Γ(1 + ε)³`.

* `f3cJ_masterValues`: the values of `f3cJ` at the seventeen masters.
* `crossDr_assembly_of_cross`: the assembly, from the value of the numerator master of f3i.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.ThreeLoopE QED.ThreeLoopE.SetECert
open QED.ThreeLoopE.SetEShp (setEConst)
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ChainProof.SetECrossDom

/-- **The values of `f3cJ` at the masters** are the physical masters times `Γ(1 + ε)³`. -/
theorem f3cJ_masterValues : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    SetEMasterValues setEPhysicalMasters (Gamma (1 + ε) ^ 3) f3cJ ε := by
  filter_upwards [f3cJ_I1_physical, f3cJ_I2, f3cJ_I3, f3cJ_I4, f3cJ_I5, f3cJ_I6, f3cJ_I7, f3cJ_I8,
    f3cJ_I9, f3cJ_I10, f3cJ_I12, f3cJ_I13, f3cJ_I14, f3cJ_I15, f3cJ_I16, f3cJ_I17, f3cJ_I18]
    with ε h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h12 h13 h14 h15 h16 h17 h18 hd
  exact ⟨h1 hd, h2 hd, h3 hd, h4 hd, h5 hd, h6 hd, h7 hd, h8 hd, h9 hd, h10 hd, h12 hd, h13 hd,
    h14 hd, h15 hd, h16 hd, h17 hd, h18 hd⟩

/-- The value of f3c in the data `crossDr`. -/
@[expose] noncomputable def f3cBareValue (d : ℂ) : ℂ := setETargetValue f3c f3cTarget f3cJ d

/-- The factor between the data `crossDr` and the combination of the masters. -/
@[expose] noncomputable def setENorm (ε : ℂ) : ℂ :=
  ((4 * Real.pi : ℝ) : ℂ) ^ (3 * ε) * Gamma (1 + ε) ^ 3

theorem setENorm_zero : setENorm 0 = 1 := by simp [setENorm]

theorem continuousAt_setENorm : ContinuousAt setENorm 0 := by
  have h0 : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hG : ContinuousAt Gamma ((1 : ℂ) + 0) := by
    rw [add_zero]
    exact (differentiableAt_Gamma_one).continuousAt
  exact ((continuousAt_const.mul continuousAt_id).const_cpow (Or.inl h0)).mul
    ((hG.comp (f := fun ε : ℂ => 1 + ε) (continuousAt_const.add continuousAt_id)).pow 3)

/-- The value of the numerator master of f3i in terms of the masters of f3c. -/
@[expose] def F3iCross : Prop := ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
  f3iVal (toVec f3i.nProp f3iNI) (4 - 2 * ε) = f3cLRI11 f3cJ (4 - 2 * ε)

/-- The ten bridge equations for the values of the families. -/
private theorem bridgeEqs (h11 : F3iCross) : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    SetEBridgeEqs (4 - 2 * ε) (bareVal f3cBareValue (4 - 2 * ε)) f3cJ := by
  filter_upwards [f3cJ_masterValues, f3aVal_bridge, f3bVal_bridge, f3dVal_bridge, f3gVal_bridge,
    f3hVal_bridge, f3iVal_bridge, f3jVal_bridge, f3iVal_I4, h11,
    setEBridge_eventually_ne_zero le_rfl] with ε hM hA hB hD hG hH hI hJ h4 h11 hQ hd
  have M := hM hd
  rw [setEBridgeQ, Poly.eval_mul, mul_ne_zero_iff] at hQ
  have b := hB hd f3cJ M.I16 M.I18 M.I14 M.I10 M.I12 M.I7 M.I15
  have e := hD hd f3cJ M.I16 M.I18 M.I14 M.I10 M.I12 M.I7 M.I15 M.I17 M.I6 M.I9 M.I5 M.I4 M.I2
    M.I13 M.I8
  exact {
    eA := hA hd f3cJ M.I18 M.I16 M.I15 M.I14 M.I10 M.I12 M.I7 M.I13 M.I3 M.I8
    eB := b
    eC := f3cJ_bridge hd hQ.2 (f3cJ_symNHolds hd)
    eD := e
    eE := b
    eF := e
    eG := hG hd f3cJ M.I17 M.I14 M.I18 M.I12 M.I6 M.I16 M.I15
    eH := hH hd f3cJ M.I16 M.I14 M.I10 M.I18
    eI := hI hd f3cJ (h4 hd) (h11 hd) M.I16 M.I14 M.I10 M.I18 M.I17 M.I12 M.I4 M.I13
    eJ := hJ hd f3cJ M.I17 M.I14 M.I16 M.I18 }

/-- **The assembly of the ten families**, from the value of the numerator master of f3i. -/
theorem crossDr_assembly_of_cross (h11 : F3iCross) : ∀ᶠ ε in irrNearNeg,
    ∑ f, crossDr f3cBareValue f (4 - 2 * ε) =
      setENorm ε * setECombination setEPhysicalMasters ε := by
  have hI := eventually_irrNear.filter_mono irrNearNeg_le_irrNear
  have hM := hI.mp ((f3cJ_masterValues.filter_mono irrNearNeg_le).mono fun _ h hd => h hd)
  refine setEBridge_assembly_of_eqs irrNearNeg_le
    (N₀ := fun ε => ((4 * Real.pi : ℝ) : ℂ) ^ (3 * ε))
    (V := fun ε => bareVal f3cBareValue (4 - 2 * ε)) (ct := fun ε => setECtDR (4 - 2 * ε))
    (hI.mp (((bridgeEqs h11).filter_mono irrNearNeg_le).mono fun _ h hd => h hd)) hM
    (setECtDR_eventually_of_masters irrNearNeg_le_irrNear hM) (Eventually.of_forall fun ε => ?_)
  simp only [crossDr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, setEConst]
  rw [show (3 : ℂ) * (2 - (4 - 2 * ε) / 2) = 3 * ε by ring,
    show (4 : ℂ) - 2 * ε - 1 = 3 - 2 * ε by ring, show (4 : ℂ) - 2 * ε - 2 = 2 - 2 * ε by ring]
  ring

end QED.ChainProof.SetECrossDom
