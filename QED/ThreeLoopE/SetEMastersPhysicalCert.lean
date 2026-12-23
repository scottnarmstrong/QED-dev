/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersPhysical
public import QED.ThreeLoopE.SetECertRelI6Statement
public import QED.ThreeLoopE.SetECertRelI7Statement
public import QED.ThreeLoopE.SetEMastersI6MasterDot
public import QED.ThreeLoopE.SetEMastersI7MasterDot
import QED.ThreeLoopD.SetDMastersPhysical
import QED.ThreeLoopE.SetEMastersI6Final
import QED.ThreeLoopE.SetEMastersI7Analytic
import QED.ThreeLoopE.SetEMastersI10K2Complete
import QED.ThreeLoopE.SetEMastersI17
import Mathlib.Analysis.Complex.ReImTopology

/-!
# From the certificate integrals to the relations of the physical masters

The certificates for `I₆` and `I₇` are stated for a value function `I` of the family `f3c`, in the
Minkowski sign convention: `(-1)^(Σν) I` is the Euclidean integral. `f3cNormalized` is that value in
the normalization of the masters.

If the cleared certificate relation `F3cRelI6At` holds at nonreal `ε` near `0` and the values at its
labels are those of the physical masters, then the relation `SetEMasters.I6Rel` holds for
`setEPhysicalMasters`; similarly for `I₇` (`setEPhysicalMasters_I6Rel_of_f3c`,
`setEPhysicalMasters_I7Rel_of_f3c`). The real `ε` follow by continuity of the masters. For the
labels of `I₆`, `I₇` and their dotted companions the hypothesis is only that the value is a line
value (`SetESixLine.IsLineValue`).
-/

@[expose] public section

open Complex Filter Topology Set QED.Algebra.IBPCert QED.ThreeLoopD QED.ThreeLoopE.SetECert

namespace QED.ThreeLoopE

/-- The value of a certificate integral at the label `n` in the normalization of the masters:
Euclidean sign `(-1)^(Σν)`, and the loop factors divided by `C(ε)`. -/
noncomputable def f3cNormalized (I : (Fin f3c.nProp → ℤ) → ℂ → ℂ) (n : List ℤ) (ε : ℂ) : ℂ :=
  (-1) ^ n.sum * I (toVec f3c.nProp n) (4 - 2 * ε) / Gamma (1 + ε) ^ 3

/-- The value of `I` at the label `n`, a label on the lines of `M` (squared line if `dotted`), is
the Euclidean integral of `M`, continued along a line of labels. -/
def F3cIsLineValue (M : SetESixLine) (dotted : Bool) (I : (Fin f3c.nProp → ℤ) → ℂ → ℂ)
    (n : List ℤ) (ε : ℂ) : Prop :=
  ∃ v, M.IsLineValue (M.nu dotted) (4 - 2 * ε) v ∧
    (-1) ^ n.sum * I (toVec f3c.nProp n) (4 - 2 * ε) =
      Gamma ((4 - 2 * ε) / 2) / Gamma (2 * (4 - 2 * ε) - if dotted then 7 else 6) * v

section Labels

variable {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ} {ε : ℂ}

theorem setEMasterI6_eq_f3cNormalized (hε : |ε.re| < 1 / 40) (h0 : ε ≠ 0)
    (h : F3cIsLineValue i6SixLine false I f3cLRI6 ε) :
    setEMasterI6 ε = f3cNormalized I f3cLRI6 ε := by
  obtain ⟨v, hv, he⟩ := h
  rw [f3cNormalized, he, setEMasterI6_eq_of_isLineValue hε h0 hv, ite_eq_right Bool.false_ne_true]

theorem setEI6F_eq_f3cNormalized (hε : |ε.re| < 1 / 40)
    (h : F3cIsLineValue i6SixLine true I f3cDotI6 ε) :
    setEI6F ε = f3cNormalized I f3cDotI6 ε := by
  obtain ⟨v, hv, he⟩ := h
  rw [f3cNormalized, he, setEI6F_eq_of_isLineValue hε hv, ite_eq_left rfl]

theorem setEMasterI7_eq_f3cNormalized (hε : |ε.re| < 1 / 40) (h0 : ε ≠ 0)
    (h : F3cIsLineValue i7SixLine false I f3cLRI7 ε) :
    setEMasterI7 ε = f3cNormalized I f3cLRI7 ε := by
  obtain ⟨v, hv, he⟩ := h
  rw [f3cNormalized, he, setEMasterI7_eq_of_isLineValue hε h0 hv, ite_eq_right Bool.false_ne_true]

theorem setEI7F_eq_f3cNormalized (hε : |ε.re| < 1 / 40)
    (h : F3cIsLineValue i7SixLine true I f3cDotI7 ε) :
    setEI7F ε = f3cNormalized I f3cDotI7 ε := by
  obtain ⟨v, hv, he⟩ := h
  rw [f3cNormalized, he, setEI7F_eq_of_isLineValue hε hv, ite_eq_left rfl]

end Labels

/-! ### Transfer from nonreal `ε` -/

private theorem setE_eventuallyEq_of_nonreal {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝[{ε : ℂ | ε.im ≠ 0}] 0] g)
    (hc : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ContinuousAt f ε ∧ ContinuousAt g ε) :
    f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
  have hcl (ε : ℂ) : ε ∈ closure {z : ℂ | z.im ≠ 0} := by
    by_cases h : ε.im ≠ 0
    · exact subset_closure h
    · have H : ε ∈ closure {z : ℂ | 0 < z.im} := by
        rw [closure_setOfPred_lt_im]
        exact le_of_eq (not_ne_iff.mp h).symm
      exact closure_mono (fun _ hx => (lt_of_lt_of_le hx le_rfl).ne') H
  have H := eventually_nhdsWithin_iff.mp h
  obtain ⟨U, hU, hUo, h0⟩ := mem_nhds_iff.mp H
  filter_upwards [hc, nhdsWithin_le_nhds (hUo.mem_nhds h0)] with ε hε hεU
  have := mem_closure_iff_nhdsWithin_neBot.mp (hcl ε)
  have he : f =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] ε] g := by
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hεU), self_mem_nhdsWithin] with z hz hz'
    exact hU hz hz'
  exact tendsto_nhds_unique ((hε.1.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hε.2.tendsto.mono_left nhdsWithin_le_nhds)

private theorem setE_continuous_of_trunc {f L : ℂ → ℂ} {n : ℕ}
    (h : HasTruncLaurent f L n) (hL : MeromorphicAt L 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt f z := by
  obtain ⟨R, hR, hEq⟩ := h
  change f =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => L z + z ^ n * R z) at hEq
  have hm := (hL.add (((MeromorphicAt.id _).pow n).mul hR.meromorphicAt)).congr hEq.symm
  exact hm.eventually_continuousAt

private theorem setE_eventually_small : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < 1 / 40 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 40)] with z hz
  simpa only [Metric.mem_ball, dist_zero_right] using hz

private theorem setE_continuous_six {f : ℂ → ℂ}
    (h : ∀ {ε : ℂ}, ‖ε‖ < 1 / 40 → ε ≠ 0 → AnalyticAt ℂ f ε) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt f z := by
  filter_upwards [nhdsWithin_le_nhds setE_eventually_small, self_mem_nhdsWithin] with z hz h0
  exact (h hz h0).continuousAt

private theorem setE_continuous_I12 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt setDMasterI12 z :=
  setE_continuous_of_trunc hasTruncLaurent_setDMasterI12 (by unfold setDLaurentI12; fun_prop)

private theorem setE_continuous_I14 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt setDMasterI14 z :=
  setE_continuous_of_trunc hasTruncLaurent_setDMasterI14 (by unfold setDLaurentI14; fun_prop)

private theorem setE_continuous_I18 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt setDMasterI18 z :=
  setE_continuous_of_trunc hasTruncLaurent_setDMasterI18 (by unfold setDLaurentI18; fun_prop)

/-- **The relation of `I₆` for the physical masters**, from the certificate relation at nonreal `ε`
and the identification of the values at its six labels. -/
theorem setEPhysicalMasters_I6Rel_of_f3c {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (hrel : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cRelI6At I ε)
    (hF : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cIsLineValue i6SixLine true I f3cDotI6 ε)
    (h6 : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cIsLineValue i6SixLine false I f3cLRI6 ε)
    (h17 : setEMasterI17 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI17)
    (h14 : setDMasterI14 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI14)
    (h12 : setDMasterI12 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI12)
    (h18 : setDMasterI18 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI18) :
    setEPhysicalMasters.I6Rel setEI6F := by
  unfold SetEMasters.I6Rel
  apply setE_eventuallyEq_of_nonreal
  · filter_upwards [hrel, hF, h6, h17, h14, h12, h18, self_mem_nhdsWithin,
      nhdsWithin_le_nhds setE_eventually_small] with ε hR hF h6 h17 h14 h12 h18 him hε
    have hr := (abs_re_le_norm ε).trans_lt hε
    have h0 : ε ≠ 0 := by rintro rfl; exact him rfl
    simp only [setEPhysicalMasters_I6, setEPhysicalMasters_I17, setEPhysicalMasters_I14,
      setEPhysicalMasters_I12, setEPhysicalMasters_I18]
    rw [setEI6F_eq_f3cNormalized hr hF, setEMasterI6_eq_f3cNormalized hr h0 h6, h17, h14, h12, h18]
    unfold F3cRelI6At at hR
    simp only [f3cNormalized, show f3cDotI6.sum = 7 from by decide +kernel,
      show f3cLRI6.sum = 6 from by decide +kernel, show f3cLRI17.sum = 4 from by decide +kernel,
      show f3cLRI14.sum = 4 from by decide +kernel, show f3cLRI12.sum = 4 from by decide +kernel,
      show f3cLRI18.sum = 3 from by decide +kernel]
    norm_num
    linear_combination (-1 / Gamma (1 + ε) ^ 3) * hR
  · have hF' := analyticAt_setEI6F.eventually_analyticAt
    filter_upwards [nhdsWithin_le_nhds hF', setE_continuous_six analyticAt_setEMasterI6,
      setE_continuous_of_trunc hasTruncLaurent_setEMasterI17
        (by unfold setELaurentI17; fun_prop),
      setE_continuous_I14, setE_continuous_I12, setE_continuous_I18]
      with ε hF h6 h17 h14 h12 h18
    have hF := hF.continuousAt
    simp only [setEPhysicalMasters_I6, setEPhysicalMasters_I17, setEPhysicalMasters_I14,
      setEPhysicalMasters_I12, setEPhysicalMasters_I18]
    constructor <;> fun_prop

/-- **The relation of `I₇` for the physical masters**, from the certificate relation at nonreal `ε`
and the identification of the values at its seven labels. -/
theorem setEPhysicalMasters_I7Rel_of_f3c {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    (hrel : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cRelI7At I ε)
    (hF : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cIsLineValue i7SixLine true I f3cDotI7 ε)
    (h7 : ∀ᶠ ε in 𝓝[{z : ℂ | z.im ≠ 0}] (0 : ℂ), F3cIsLineValue i7SixLine false I f3cLRI7 ε)
    (h10 : setEMasterI10 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI10)
    (h16 : setDMasterI16 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI16)
    (h14 : setDMasterI14 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI14)
    (h12 : setDMasterI12 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI12)
    (h18 : setDMasterI18 =ᶠ[𝓝[{z : ℂ | z.im ≠ 0}] 0] f3cNormalized I f3cLRI18) :
    setEPhysicalMasters.I7Rel setEI7F := by
  unfold SetEMasters.I7Rel
  apply setE_eventuallyEq_of_nonreal
  · filter_upwards [hrel, hF, h7, h10, h16, h14, h12, h18, self_mem_nhdsWithin,
      nhdsWithin_le_nhds setE_eventually_small] with ε hR hF h7 h10 h16 h14 h12 h18 him hε
    have hr := (abs_re_le_norm ε).trans_lt hε
    have h0 : ε ≠ 0 := by rintro rfl; exact him rfl
    simp only [setEPhysicalMasters_I7, setEPhysicalMasters_I10, setEPhysicalMasters_I16,
      setEPhysicalMasters_I14, setEPhysicalMasters_I12, setEPhysicalMasters_I18]
    rw [setEI7F_eq_f3cNormalized hr hF, setEMasterI7_eq_f3cNormalized hr h0 h7, h10, h16, h14,
      h12, h18]
    unfold F3cRelI7At at hR
    simp only [f3cNormalized, show f3cDotI7.sum = 7 from by decide +kernel,
      show f3cLRI7.sum = 6 from by decide +kernel, show f3cLRI10.sum = 5 from by decide +kernel,
      show f3cLRI16.sum = 4 from by decide +kernel, show f3cLRI14.sum = 4 from by decide +kernel,
      show f3cLRI12.sum = 4 from by decide +kernel, show f3cLRI18.sum = 3 from by decide +kernel]
    norm_num
    linear_combination (-1 / Gamma (1 + ε) ^ 3) * hR
  · have hF' := analyticAt_setEI7F.eventually_analyticAt
    filter_upwards [nhdsWithin_le_nhds hF', setE_continuous_six analyticAt_setEMasterI7,
      setE_continuous_of_trunc hasTruncLaurent_setEMasterI10
        (by unfold setELaurentI10; fun_prop),
      setE_continuous_of_trunc hasTruncLaurent_setDMasterI16
        (by unfold setDLaurentI16; fun_prop),
      setE_continuous_I14, setE_continuous_I12, setE_continuous_I18]
      with ε hF h7 h10 h16 h14 h12 h18
    have hF := hF.continuousAt
    simp only [setEPhysicalMasters_I7, setEPhysicalMasters_I10, setEPhysicalMasters_I16,
      setEPhysicalMasters_I14, setEPhysicalMasters_I12, setEPhysicalMasters_I18]
    constructor <;> fun_prop

end QED.ThreeLoopE
