/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetEFamilyLimits
public import QED.ThreeLoopE.SetESep
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interior limits of a family of set (e)

Family-independent. Let `J d` be a density on the parameters `ι → ℝ`, dominated by one integrable
function for `d` near `4` (`SepDom`), measurable in the parameters and continuous in `d` at `4`.

* `setERegulator ph m r` is the factor `∏ (exp (-(m_γ/m)² αᵢ) - exp (-(Λ/m)² αᵢ))` over the photon
  parameters `i ∈ ph`, at `r = (m_γ, Λ)`. It is the Schwinger form of the regulated photon
  propagators, in units of the electron mass `m`.
* `SetEInterior ph S J`: the hypotheses on the density.
* `SetEInterior.tendsto_regulated`, `SetEInterior.tendsto_dim`: the integral of the regulated
  density at `d = 4`, along `m_γ → 0+`, `Λ → ∞` independently, and the integral of `J d`, as
  `d → 4`, tend to the integral of `J 4`.
* `SetEInterior.hmodel`, `SetEInterior.hDR`: the hypotheses of the same names of
  `QED.ChainProof.SetECtProj.isFormFactorPair_vertexSetE_pauli_limit_of_diagrams`, for one family,
  with the remainders `setERm`, `setERd` and the finite part `setEFin`.

**The normalization is not checked by these theorems.** They hold for every factor `c d` that is
continuous at `4`, and for every function `a` or `dr`, because the remainders are defined as
differences. The factor `setEConst` is the one of `docs/campaign/SETE-NORMALIZATION.md`, an offline
derivation. Only a proof of the link between the diagrams and the bare density can confirm it.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QED.ThreeLoopE.SetEShp

open SetESep

variable {ι : Type*}

/-! ### The regulator -/

/-- The regulator factor of the photon parameters `ph`, at `r = (m_γ, Λ)` and electron mass `m`. -/
noncomputable def setERegulator (ph : Finset ι) (m : ℝ) (r : ℝ × ℝ) (α : ι → ℝ) : ℝ :=
  ∏ i ∈ ph, (Real.exp (-((r.1 / m) ^ 2 * α i)) - Real.exp (-((r.2 / m) ^ 2 * α i)))

theorem measurable_setERegulator (ph : Finset ι) (m : ℝ) (r : ℝ × ℝ) :
    Measurable (setERegulator ph m r) := by
  unfold setERegulator
  exact Finset.measurable_fun_prod _ fun i _ => by fun_prop

/-- The regulator factor is bounded by `1`. -/
theorem norm_setERegulator_le (ph : Finset ι) (m : ℝ) (r : ℝ × ℝ) {α : ι → ℝ}
    (h : ∀ i ∈ ph, 0 < α i) : ‖setERegulator ph m r α‖ ≤ 1 := by
  rw [setERegulator, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
  have b : ∀ s : ℝ, 0 < Real.exp (-(s ^ 2 * α i)) ∧ Real.exp (-(s ^ 2 * α i)) ≤ 1 := fun s =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (sq_nonneg s) (h i hi).le))⟩
  obtain ⟨a1, a2⟩ := b (r.1 / m)
  obtain ⟨b1, b2⟩ := b (r.2 / m)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The regulator factor tends to `1` when `m_γ → 0+` and `Λ → ∞` independently. -/
theorem tendsto_setERegulator (ph : Finset ι) {m : ℝ} (hm : 0 < m) {α : ι → ℝ}
    (h : ∀ i ∈ ph, 0 < α i) :
    Tendsto (fun r => setERegulator ph m r α) (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
  have key : ∀ i ∈ ph, Tendsto (fun r : ℝ × ℝ =>
      Real.exp (-((r.1 / m) ^ 2 * α i)) - Real.exp (-((r.2 / m) ^ 2 * α i)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
    intro i hi
    have h1 : Tendsto (fun s : ℝ => Real.exp (-((s / m) ^ 2 * α i))) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun s : ℝ => Real.exp (-((s / m) ^ 2 * α i)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => Real.exp (-((s / m) ^ 2 * α i))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_id.atTop_div_const hm)).atTop_mul_const (h i hi))
    simpa using (h1.comp tendsto_fst).sub (h2.comp tendsto_snd)
  simpa [setERegulator] using tendsto_finsetProd ph key

/-! ### The hypotheses on the density and the two limits -/

/-- **The hypotheses on the density of a family**: on the set `S` of positive photon parameters
`ph`, one integrable majorant near `d = 4`, measurability, and continuity in `d` at `4`. -/
structure SetEInterior [Fintype ι] (ph : Finset ι) (S : Set (ι → ℝ)) (J : ℂ → (ι → ℝ) → ℂ) :
    Prop where
  meas_set : MeasurableSet S
  pos : ∀ α ∈ S, ∀ i ∈ ph, 0 < α i
  dom : ∃ N ∈ 𝓝 (4 : ℂ), SepDom volume S N J
  meas : ∀ d, Measurable (J d)
  cont : ∀ α ∈ S, ContinuousAt (fun d => J d α) 4

namespace SetEInterior

variable [Fintype ι] {ph : Finset ι} {S : Set (ι → ℝ)} {J : ℂ → (ι → ℝ) → ℂ}

private theorem limits (h : SetEInterior ph S J) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r => ∫ α in S, (setERegulator ph m r α : ℂ) * J 4 α) (𝓝[>] 0 ×ˢ atTop)
        (𝓝 (∫ α in S, J 4 α)) ∧
      Tendsto (fun d => ∫ α in S, J d α) (𝓝 4) (𝓝 (∫ α in S, J 4 α)) := by
  obtain ⟨N, hN, g, hg, b⟩ := h.dom
  have ae : ∀ {p : (ι → ℝ) → Prop}, (∀ α ∈ S, p α) → ∀ᵐ α ∂volume.restrict S, p α := fun hp =>
    (ae_restrict_iff' h.meas_set).2 (Eventually.of_forall hp)
  exact QED.ChainProof.SetEFam.interior_limits hg
    (Eventually.of_forall fun d => (h.meas d).aestronglyMeasurable)
    (eventually_of_mem hN fun d hd => ae (b d hd)) (ae h.cont)
    (Eventually.of_forall fun r => (measurable_setERegulator ph m r).aestronglyMeasurable)
    (Eventually.of_forall fun r => ae fun α hα => norm_setERegulator_le ph m r (h.pos α hα))
    (ae fun α hα => tendsto_setERegulator ph hm (h.pos α hα))

/-- **The limit in the photon regulators** of the regulated integral at `d = 4`. -/
theorem tendsto_regulated (h : SetEInterior ph S J) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun r => ∫ α in S, (setERegulator ph m r α : ℂ) * J 4 α) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (∫ α in S, J 4 α)) := (h.limits hm).1

/-- **The limit in the dimension** of the integral, without photon regulators. -/
theorem tendsto_dim (h : SetEInterior ph S J) :
    Tendsto (fun d => ∫ α in S, J d α) (𝓝 4) (𝓝 (∫ α in S, J 4 α)) := (h.limits one_pos).2

end SetEInterior

/-! ### The remainders and the finite part -/

/-- The remainder on the model side: the value `a` of the diagrams minus the regulated interior
integral, with the factor `c`. -/
noncomputable def setERm [Fintype ι] (c : ℂ) (ph : Finset ι) (S : Set (ι → ℝ))
    (J : ℂ → (ι → ℝ) → ℂ) (m : ℝ) (a : ℝ → ℝ → ℝ) (mγ Λ : ℝ) : ℂ :=
  a mγ Λ - c * ∫ α in S, (setERegulator ph m (mγ, Λ) α : ℂ) * J 4 α

/-- The remainder in dimensional regularization: the value `dr` of the family minus the interior
integral in dimension `d`, with the factor `c d`. -/
noncomputable def setERd [Fintype ι] (c : ℂ → ℂ) (S : Set (ι → ℝ)) (J : ℂ → (ι → ℝ) → ℂ)
    (dr : ℂ → ℂ) (d : ℂ) : ℂ := dr d - c d * ∫ α in S, J d α

/-- The finite part of the family: `c` times the interior integral at `d = 4`, as a real number. -/
noncomputable def setEFin [Fintype ι] (c : ℝ) (S : Set (ι → ℝ)) (J : ℂ → (ι → ℝ) → ℂ) : ℝ :=
  c * ∫ α in S, (J 4 α).re

/-- If the density is real at `d = 4`, the finite part is the complex integral. -/
theorem setEFin_eq [Fintype ι] {c : ℝ} {S : Set (ι → ℝ)} {J : ℂ → (ι → ℝ) → ℂ}
    (hS : MeasurableSet S) (hr : ∀ α ∈ S, (J 4 α).im = 0) :
    (setEFin c S J : ℂ) = c * ∫ α in S, J 4 α := by
  rw [setEFin, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  exact setIntegral_congr_fun hS fun α hα => Complex.ext rfl (hr α hα).symm

namespace SetEInterior

variable [Fintype ι] {ph : Finset ι} {S : Set (ι → ℝ)} {J : ℂ → (ι → ℝ) → ℂ}

/-- **The hypothesis `hmodel` for one family**, for every value `a` of its diagrams. -/
theorem hmodel (h : SetEInterior ph S J) (hr : ∀ α ∈ S, (J 4 α).im = 0) {m : ℝ} (hm : 0 < m)
    (c : ℝ) (a : ℝ → ℝ → ℝ) :
    Tendsto (fun r : ℝ × ℝ => (a r.1 r.2 : ℂ) - setERm c ph S J m a r.1 r.2)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (setEFin c S J : ℂ)) := by
  simp only [setERm, sub_sub_cancel, setEFin_eq h.meas_set hr]
  exact (h.tendsto_regulated hm).const_mul _

/-- **The hypothesis `hDR` for one family**, for every value `dr` in dimensional regularization
and every factor `c` that is continuous at `d = 4`. -/
theorem hDR (h : SetEInterior ph S J) (hr : ∀ α ∈ S, (J 4 α).im = 0) {l : Filter ℂ}
    (hl : l ≤ 𝓝[≠] (0 : ℂ)) {c : ℂ → ℂ} {c₀ : ℝ} (hc : ContinuousAt c 4) (hc₀ : c 4 = c₀)
    (dr : ℂ → ℂ) :
    Tendsto (fun ε : ℂ => dr (4 - 2 * ε) - setERd c S J dr (4 - 2 * ε)) l
      (𝓝 (setEFin c₀ S J : ℂ)) := by
  simp only [setERd, sub_sub_cancel, setEFin_eq h.meas_set hr]
  rw [← hc₀]
  have e : Tendsto (fun ε : ℂ => 4 - 2 * ε) l (𝓝 4) := by
    have : Continuous fun ε : ℂ => 4 - 2 * ε := by fun_prop
    simpa using (this.tendsto 0).mono_left (hl.trans nhdsWithin_le_nhds)
  exact (hc.tendsto.comp e).mul (h.tendsto_dim.comp e)

end SetEInterior

/-! ### The factor of set (e) -/

/-- **The factor between the certificate normalization and the coefficient of `(α/π)³`**,
`(4 π) ^ (3 (2 - d / 2)) / (512 (d - 1) (d - 2))`. Here `512 = 64 · 8`: the projector on `F₂` is
`1 / (8 (d - 1) (d - 2))`, which is `1 / 48` at `d = 4`; the three loops give
`(e² / (16 π²))³ (4 π) ^ (3 (2 - d / 2))`, and `64 π⁶ / e⁶` times `(e² / (16 π²))³` is `1 / 64`.

For one and two loops the factor `e² / (2 π)⁴` per loop is in Lean (`linkOneK`, `linkTwoK` of
`QED.ChainProof.SetECtNumLink`, with `I` per loop from the contour). For three loops, the value at
`d = 4` is in Lean: `familyDiagLink_aSetE` (`QED.ChainProof.SetEThreeLinks`) gives the values of the
diagrams of the ten families with the factor `setEConst 4`. Only `d = 4` matters for the
normalization. For other `d` the factor is an offline derivation
(`docs/campaign/SETE-NORMALIZATION.md`); the theorems of this file do not depend on it. -/
noncomputable def setEConst (d : ℂ) : ℂ :=
  ((4 * Real.pi : ℝ) : ℂ) ^ (3 * (2 - d / 2)) / (512 * (d - 1) * (d - 2))

theorem setEConst_four : setEConst 4 = ((1 / 3072 : ℝ) : ℂ) := by
  have e : (3 : ℂ) * (2 - 4 / 2) = 0 := by norm_num
  rw [setEConst, e, Complex.cpow_zero]; norm_num

theorem continuousAt_setEConst : ContinuousAt setEConst 4 := by
  have h4 : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by have := Real.pi_pos; positivity)
  have h1 : Continuous fun d : ℂ => ((4 * Real.pi : ℝ) : ℂ) ^ (3 * (2 - d / 2)) :=
    (by fun_prop : Continuous fun d : ℂ => 3 * (2 - d / 2)).const_cpow (Or.inl h4)
  exact h1.continuousAt.div (by fun_prop) (by norm_num)

end QED.ThreeLoopE.SetEShp
