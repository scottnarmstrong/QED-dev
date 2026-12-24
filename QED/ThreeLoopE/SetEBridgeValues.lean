/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEBridgeSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Set (e): the assembly from the values of the ten bridges

`setEBridge_assembly` assumes the relations of all ten families for every label
(`SetEBridgeHyps`). Its proof uses them only through the ten bridge equations. Here these equations
are the hypothesis (`SetEBridgeEqs`), for any numbers `V f`, the family values. So each family can
be reduced by its own value function, at the dimensions where that function is defined, and no
relation of one family is assumed for another.

* `setEBridge_sum_of_eqs`: the identity of `setEBridge_sum`.
* `setEBridge_assembly_of_eqs`: the assembly along any filter `l ≤ 𝓝[≠] 0`, for example
  `irrNearNeg`.
-/

public section

namespace QED.ThreeLoopE.SetECert

open Filter Topology QED.Algebra.IBPCert

/-- A combination of values `J` of `f3c` over the denominator `q`. -/
@[expose] noncomputable def setEBridgeRhs (ms : LinComb) (q : Poly)
    (J : (Fin f3c.nProp → ℤ) → ℂ → ℂ) (d : ℂ) : ℂ :=
  (ms.map fun m => Poly.eval d m.2 / Poly.eval d q * J (toVec f3c.nProp m.1) d).sum

/-- **The ten bridge equations at `d`** for the family values `V 0, …, V 9` of `f3a, …, f3j`. -/
structure SetEBridgeEqs (d : ℂ) (V : Fin 10 → ℂ) (J : (Fin f3c.nProp → ℤ) → ℂ → ℂ) : Prop where
  eA : V 0 = setEBridgeRhs f3aBridgeLR f3aDen J d
  eB : V 1 = setEBridgeRhs f3bBridgeLR f3bDen J d
  eC : V 2 = setEBridgeRhs f3cBridgeLR f3cBridgeDen J d +
    Poly.eval d f3cBridgeI1 / Poly.eval d f3cBridgeDen * f3cLRI1 J d
  eD : V 3 = setEBridgeRhs f3dBridgeLR f3dDen J d
  eE : V 4 = setEBridgeRhs f3bBridgeLR f3bDen J d
  eF : V 5 = setEBridgeRhs f3dBridgeLR f3dDen J d
  eG : V 6 = setEBridgeRhs f3gBridgeLR f3gDen J d
  eH : V 7 = setEBridgeRhs f3hBridgeLR f3hDen J d
  eI : V 8 = setEBridgeRhs f3iBridgeLR f3iBridgeDen J d
  eJ : V 9 = setEBridgeRhs f3jBridgeLR f3jDen J d

/-- **The sum of the ten bridges**, from the bridge equations. -/
theorem setEBridge_sum_of_eqs (ε : ℂ) (hQ : Poly.eval (4 - 2 * ε) setEBridgeQ ≠ 0)
    {V : Fin 10 → ℂ} {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ} (h : SetEBridgeEqs (4 - 2 * ε) V J) :
    ∑ f, V f + setEBridgeCt J (4 - 2 * ε) =
      512 * (3 - 2 * ε) * (2 - 2 * ε) * setESurveyValue J ε := by
  set d : ℂ := 4 - 2 * ε with hdd
  rw [setEBridgeQ, Poly.eval_mul, mul_ne_zero_iff] at hQ
  have hL := hQ.1
  have eS : Poly.eval d setEBridgeS = 512 * (3 - 2 * ε) * (2 - 2 * ε) := by
    simp only [setEBridgeS, Poly.eval, hdd]; push_cast; ring
  have hS : Poly.eval d setEBridgeS ≠ 0 := by
    have e := setEBridge_eval_eq d (p := Poly.mul setEBridgeS setEBridgeLRed)
      (q := Poly.smul 512 setEBridgeL) (by decide +kernel)
    rw [Poly.eval_mul, Poly.eval_smul] at e
    intro h0
    rw [h0, zero_mul] at e
    exact mul_ne_zero (by norm_num) hL e.symm
  have hSL := mul_ne_zero hS hL
  set X : List ℤ → ℂ := fun l => J (toVec f3c.nProp l) d with hX
  have kA : Poly.isZero (Poly.add (Poly.mul f3aDen setEBridgeCofA) (Poly.neg setEBridgeL))
      = true := by decide +kernel
  have kB : Poly.isZero (Poly.add (Poly.mul f3bDen setEBridgeCofB) (Poly.neg setEBridgeL))
      = true := by decide +kernel
  have kC : Poly.isZero (Poly.add (Poly.mul f3cBridgeDen setEBridgeCofC) (Poly.neg setEBridgeL))
      = true := by decide +kernel
  have kD : Poly.isZero (Poly.add (Poly.mul f3dDen setEBridgeCofD) (Poly.neg setEBridgeL))
      = true := by decide +kernel
  have kG : Poly.isZero (Poly.add (Poly.mul f3gDen setEBridgeCofG) (Poly.neg setEBridgeL))
      = true := by decide +kernel
  have kH : Poly.isZero (Poly.add (Poly.mul f3hDen setEBridgeCofH) (Poly.neg setEBridgeL))
      = true := by decide +kernel
  have kI : Poly.isZero (Poly.add (Poly.mul f3iBridgeDen setEBridgeCofI) (Poly.neg setEBridgeL))
      = true := by decide +kernel
  have kJ : Poly.isZero (Poly.add (Poly.mul f3jDen setEBridgeCofJ) (Poly.neg setEBridgeL))
      = true := by decide +kernel
  -- a bridge `V = Σ (n / q) J(LR)` over the common denominator
  have key : ∀ {q c : Poly} {ms : LinComb} {V : ℂ},
      Poly.isZero (Poly.add (Poly.mul q c) (Poly.neg setEBridgeL)) = true →
      V = (ms.map fun m => Poly.eval d m.2 / Poly.eval d q * J (toVec f3c.nProp m.1) d).sum →
      V * Poly.eval d setEBridgeL = Poly.eval d c * LinComb.eval X d ms := by
    intro q c ms V hk hV
    have e := setEBridge_eval_eq d hk
    rw [Poly.eval_mul] at e
    have hq := setEBridge_ne_zero d hk hL
    rw [hV, sum_map_div_mul X d, ← e]
    field_simp
  have vA := key kA h.eA
  have vB := key kB h.eB
  have vD := key kD h.eD
  have vE := key kB h.eE
  have vF := key kD h.eF
  have vG := key kG h.eG
  have vH := key kH h.eH
  have vI := key kI h.eI
  have vJ := key kJ h.eJ
  -- `f3c`, with its separate term in `I₁`
  have vC : V 2 * Poly.eval d setEBridgeL =
      Poly.eval d setEBridgeCofC * LinComb.eval X d f3cBridgeLR
        + setECoeffI1 ε * f3cLRI1 J d
          * (Poly.eval d setEBridgeS * Poly.eval d setEBridgeL) := by
    have e := setEBridge_eval_eq d kC
    rw [Poly.eval_mul] at e
    have hq := setEBridge_ne_zero d kC hL
    have e1 : Poly.eval d f3cBridgeI1 / Poly.eval d f3cBridgeDen =
        setECoeffI1 ε * Poly.eval d setEBridgeS := by
      have k1 := setEBridge_eval_eq d (p := Poly.mul f3cBridgeI1 setEBridgeDenom1)
        (q := Poly.mul (Poly.mul setEBridgeS setEBridgeNum1) f3cBridgeDen) (by decide +kernel)
      rw [Poly.eval_mul, Poly.eval_mul, Poly.eval_mul] at k1
      have hn : Poly.eval d setEBridgeNum1 = setENumI1 d := by
        simp only [setEBridgeNum1, Poly.eval, setENumI1]; push_cast; ring
      have hden : Poly.eval d setEBridgeDenom1 = setEDenI1 d := by
        simp only [setEBridgeDenom1, Poly.eval, setEDenI1]; push_cast; ring
      have hD1 : setEDenI1 d ≠ 0 := by
        rw [← hden]
        exact setEBridge_ne_zero d (c := setEBridgeK1) (l := Poly.mul setEBridgeS setEBridgeL)
          (by decide +kernel) (by rw [Poly.eval_mul]; exact hSL)
      rw [hn, hden] at k1
      rw [setECoeffI1, ← hdd, div_mul_eq_mul_div, div_eq_div_iff hq hD1]
      linear_combination k1
    have hsum : V 2 =
        LinComb.eval X d f3cBridgeLR / Poly.eval d f3cBridgeDen
          + Poly.eval d f3cBridgeI1 / Poly.eval d f3cBridgeDen * f3cLRI1 J d := by
      rw [← sum_map_div_mul X d]
      exact h.eC
    rw [hsum, e1, ← e]
    field_simp
  -- the checked identity of the coefficients
  have hclaim : LinComb.eval X d setEBridgeClaim = LinComb.eval X d setEBridgeTarget := by
    have h0 := LinComb.eval_eq_zero_of_vanishes X d (z := fun _ => false) (by simp)
      setEBridgeClaim_check
    have hm : Poly.eval d [-1] = -1 := by simp [Poly.eval]
    rw [LinComb.eval_ofTerms, setEBridge_eval_append, LinComb.eval_smul, hm] at h0
    linear_combination h0
  simp only [setEBridgeClaim, setEBridge_eval_append, LinComb.eval_smul, Poly.eval_smul,
    LinComb.eval_cons, LinComb.eval_nil, Poly.eval_mul, add_zero] at hclaim
  -- assemble
  have hct : setEBridgeCt J d * Poly.eval d setEBridgeL =
      Poly.eval d setEBridgeCtNum15 * Poly.eval d setEBridgeCtH15 * X f3cLRI15
        + Poly.eval d setEBridgeCtNum16 * Poly.eval d setEBridgeCtH16 * X f3cLRI16
        + Poly.eval d setEBridgeCtNum18 * Poly.eval d setEBridgeCtH18 * X f3cLRI18 := by
    rw [← setEBridge_ct15 d hL, ← setEBridge_ct16 d hL, ← setEBridge_ct18 d hL]
    simp only [setEBridgeCt, hX]
    ring
  have hsv : setESurveyValue J ε * (Poly.eval d setEBridgeS * Poly.eval d setEBridgeL) =
      setECoeffI1 ε * f3cLRI1 J d * (Poly.eval d setEBridgeS * Poly.eval d setEBridgeL)
        + LinComb.eval X d setEBridgeTarget := by
    have e2 := setEBridge_coeff2 ε hSL
    have e3 := setEBridge_coeff3 ε hSL
    have e4 := setEBridge_coeff4 ε hSL
    have e5 := setEBridge_coeff5 ε hSL
    have e6 := setEBridge_coeff6 ε hSL
    have e7 := setEBridge_coeff7 ε hSL
    have e8 := setEBridge_coeff8 ε hSL
    have e9 := setEBridge_coeff9 ε hSL
    have e10 := setEBridge_coeff10 ε hSL
    have e12 := setEBridge_coeff12 ε hSL
    have e13 := setEBridge_coeff13 ε hSL
    have e14 := setEBridge_coeff14 ε hSL
    have e15 := setEBridge_coeff15 ε hSL
    have e16 := setEBridge_coeff16 ε hSL
    have e17 := setEBridge_coeff17 ε hSL
    have e18 := setEBridge_coeff18 ε hSL
    rw [← hdd] at e2 e3 e4 e5 e6 e7 e8 e9 e10 e12 e13 e14 e15 e16 e17 e18
    simp only [setEBridgeTarget, LinComb.eval_cons, LinComb.eval_nil, Poly.eval_mul, add_zero,
      setESurveyValue, ← hdd, hX]
    linear_combination J (toVec f3c.nProp f3cLRI2) d * e2
      + J (toVec f3c.nProp f3cLRI3) d * e3 + J (toVec f3c.nProp f3cLRI4) d * e4
      + J (toVec f3c.nProp f3cLRI5) d * e5 + J (toVec f3c.nProp f3cLRI6) d * e6
      + J (toVec f3c.nProp f3cLRI7) d * e7 + J (toVec f3c.nProp f3cLRI8) d * e8
      + J (toVec f3c.nProp f3cLRI9) d * e9 + J (toVec f3c.nProp f3cLRI10) d * e10
      + J (toVec f3c.nProp f3cLRI12) d * e12 + J (toVec f3c.nProp f3cLRI13) d * e13
      + J (toVec f3c.nProp f3cLRI14) d * e14 + J (toVec f3c.nProp f3cLRI15) d * e15
      + J (toVec f3c.nProp f3cLRI16) d * e16 + J (toVec f3c.nProp f3cLRI17) d * e17
      + J (toVec f3c.nProp f3cLRI18) d * e18
  have hsum : ∑ f, V f = V 0 + V 1 + V 2 + V 3 + V 4 + V 5 + V 6 + V 7 + V 8 + V 9 := by
    simp [Fin.sum_univ_succ, add_assoc]
  refine mul_right_cancel₀ hL ?_
  rw [← eS, hsum]
  linear_combination vA + vB + vC + vD + vE + vF + vG + vH + vI + vJ + hct + hclaim - hsv

/-- **The assembly identity of set (e) from the bridge equations.** As `setEBridge_assembly`, with
the ten bridge equations in place of the relations of the families. -/
theorem setEBridge_assembly_of_eqs {l : Filter ℂ} (hl : l ≤ 𝓝[≠] (0 : ℂ)) {V : ℂ → Fin 10 → ℂ}
    {J : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {M : SetEMasters} {g N₀ ct : ℂ → ℂ} {dr : Fin 10 → ℂ → ℂ}
    (hB : ∀ᶠ ε in l, SetEBridgeEqs (4 - 2 * ε) (V ε) J)
    (hM : ∀ᶠ ε in l, SetEMasterValues M (g ε) J ε)
    (hct : ∀ᶠ ε in l, ct ε = setEBridgeCt J (4 - 2 * ε))
    (hdr : ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) =
      N₀ ε * (∑ f, V ε f + ct ε) / (512 * (3 - 2 * ε) * (2 - 2 * ε))) :
    ∀ᶠ ε in l, ∑ f, dr f (4 - 2 * ε) = (N₀ ε * g ε) * setECombination M ε := by
  filter_upwards [hB, hM, hct, hdr, setEBridge_eventually_ne_zero hl,
    setEBridge_eventually_factor_ne_zero hl] with ε hB hM hct hdr hQ hS
  rw [hdr, hct, setEBridge_sum_of_eqs ε hQ hB, setESurveyValue_eq hM, div_eq_iff hS]
  ring

end QED.ThreeLoopE.SetECert
