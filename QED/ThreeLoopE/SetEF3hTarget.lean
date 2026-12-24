/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.IrrDim
public import QED.ThreeLoopE.SetEBridgeSum
public import QED.ThreeLoopE.SetEF3hMasters
public import QED.ThreeLoopE.SetEMastersPhysical

/-!
# The value of `f3h` in the physical masters

* `f3hVal_target`: the target combination of `f3h` on its value function is `Γ(1 + ε)³` times the
  certified combination of the physical masters `I₁₆, I₁₄, I₁₀, I₁₈`, at all `ε ≠ 0` near `0` with
  `4 - 2 ε` irrational. There is no hypothesis on integrals.
* `f3hVal_target_irrNearNeg`: the same along real `ε → 0`, `ε < 0`, that is `d > 4`.
* `f3hVal_bridge`: the bridge of `f3h` to values `J` of `f3c`, from the values of `J` at these four
  masters only.
-/

public section

open Complex Filter Topology QED.Algebra.IBPCert QED.DimReg QED.ThreeLoopD
open QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The coefficient of the `j`-th master of the certificate of `f3h`. -/
@[expose] noncomputable def f3hCoeff (j : ℕ) (d : ℂ) : ℂ :=
  Poly.eval d (f3hMasters.getD j ([], [])).2 / Poly.eval d f3hDen

/-- The common denominator of `f3h` does not vanish for small `ε ≠ 0`. -/
theorem f3hDen_eventually_ne_zero :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Poly.eval (4 - 2 * ε) f3hDen ≠ 0 := by
  obtain ⟨s, hs⟩ := Poly.exists_finset_eval_ne_zero (K := ℂ) f3hDen_ne_zero
  have hT : ((fun ε : ℂ => 4 - 2 * ε) ⁻¹' (s : Set ℂ)).Finite :=
    s.finite_toSet.preimage fun a _ b _ hab => by
      have h2 : (2 : ℂ) * a = 2 * b := by linear_combination -hab
      exact mul_left_cancel₀ two_ne_zero h2
  exact (hT.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)).mono
    fun ε hε => hs _ hε

private theorem masters_eq : f3hMasters =
    [([1, 1, 0, 0, 1, 1, 0, 0, 0], (f3hMasters.getD 0 ([], [])).2),
      ([0, 1, 1, 0, 1, 1, 0, 0, 0], (f3hMasters.getD 1 ([], [])).2),
      ([1, 1, 1, 0, 1, 1, 0, 0, 0], (f3hMasters.getD 2 ([], [])).2),
      ([0, 0, 0, 1, 1, 1, 0, 0, 0], (f3hMasters.getD 3 ([], [])).2)] := by
  decide +kernel

/-- **The value of `f3h`**: numerators included, without hypotheses on integrals. -/
theorem f3hVal_target : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    setETargetValue f3h f3hTarget f3hVal (4 - 2 * ε) = Gamma (1 + ε) ^ 3 *
      (f3hCoeff 0 (4 - 2 * ε) * setEPhysicalMasters.I16 ε
        + f3hCoeff 1 (4 - 2 * ε) * setEPhysicalMasters.I14 ε
        - f3hCoeff 2 (4 - 2 * ε) * setEPhysicalMasters.I10 ε
        - f3hCoeff 3 (4 - 2 * ε) * setEPhysicalMasters.I18 ε) := by
  filter_upwards [f3hDen_eventually_ne_zero, f3hVal_I16, f3hVal_I14, f3hVal_I10, f3hVal_I18]
    with ε hq h16 h14 h10 h18 hd
  have h := congrArg (fun l : LinComb => (l.map fun m => Poly.eval (4 - 2 * ε) m.2 /
    Poly.eval (4 - 2 * ε) f3hDen * f3hVal (toVec f3h.nProp m.1) (4 - 2 * ε)).sum) masters_eq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
  rw [setETargetValue, f3hVal_reduction hd hq, h, h16 hd, h14 hd, h10 hd, h18 hd,
    setEPhysicalMasters_I16, setEPhysicalMasters_I14, setEPhysicalMasters_I10,
    setEPhysicalMasters_I18]
  simp only [f3hCoeff]
  ring

/-- **The value of `f3h`** along `d → 4`, `d > 4` real and irrational. -/
theorem f3hVal_target_irrNearNeg : ∀ᶠ ε in irrNearNeg,
    setETargetValue f3h f3hTarget f3hVal (4 - 2 * ε) = Gamma (1 + ε) ^ 3 *
      (f3hCoeff 0 (4 - 2 * ε) * setEPhysicalMasters.I16 ε
        + f3hCoeff 1 (4 - 2 * ε) * setEPhysicalMasters.I14 ε
        - f3hCoeff 2 (4 - 2 * ε) * setEPhysicalMasters.I10 ε
        - f3hCoeff 3 (4 - 2 * ε) * setEPhysicalMasters.I18 ε) := by
  filter_upwards [irrNearNeg_le f3hVal_target, irrNearNeg_le_irrNear eventually_irrNear]
    with ε h hd
  exact h hd

/-- **The bridge of `f3h`** to any values `J` of `f3c` with the physical values at the four masters
of `f3h`. The four hypotheses are fields of `SetEMasterValues`. -/
theorem f3hVal_bridge : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Irr (4 - 2 * ε) →
    ∀ J : (Fin f3c.nProp → ℤ) → ℂ → ℂ,
    J (toVec f3c.nProp f3cLRI16) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I16 ε →
    J (toVec f3c.nProp f3cLRI14) (4 - 2 * ε) =
      Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I14 ε →
    J (toVec f3c.nProp f3cLRI10) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I10 ε) →
    J (toVec f3c.nProp f3cLRI18) (4 - 2 * ε) =
      -(Gamma (1 + ε) ^ 3 * setEPhysicalMasters.I18 ε) →
    setETargetValue f3h f3hTarget f3hVal (4 - 2 * ε) = (f3hBridgeLR.map fun m =>
      Poly.eval (4 - 2 * ε) m.2 / Poly.eval (4 - 2 * ε) f3hDen *
        J (toVec f3c.nProp m.1) (4 - 2 * ε)).sum := by
  filter_upwards [f3hDen_eventually_ne_zero, f3hVal_I16, f3hVal_I14, f3hVal_I10, f3hVal_I18]
    with ε hq h16 h14 h10 h18 hd J j16 j14 j10 j18
  rw [setETargetValue, f3hVal_reduction hd hq]
  have hl : f3hToLR = [([1, 1, 0, 0, 1, 1, 0, 0, 0], f3cLRI16),
      ([0, 1, 1, 0, 1, 1, 0, 0, 0], f3cLRI14), ([1, 1, 1, 0, 1, 1, 0, 0, 0], f3cLRI10),
      ([0, 0, 0, 1, 1, 1, 0, 0, 0], f3cLRI18)] := by decide +kernel
  have hx : f3hCrossHold f3hVal J (4 - 2 * ε) := by
    intro p hp
    rw [hl] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (h16 hd).trans j16.symm
    · exact (h14 hd).trans j14.symm
    · exact (h10 hd).trans j10.symm
    · exact (h18 hd).trans j18.symm
  exact bridge_sum_relabel hx f3hToLR_mem fun p =>
    Poly.eval (4 - 2 * ε) p / Poly.eval (4 - 2 * ε) f3hDen

end QED.ThreeLoopE
