/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersLaurent
public import QED.ThreeLoopD.SetDMastersI3Wire
public import QED.ThreeLoopD.SetDMastersI3FValX

/-!
# Set (e) Laurent reduction for the master I₃

The set (d) relation gives the set (e) expansion through the linear term
once the value and first derivative of the finite dotted integral are supplied.
-/

@[expose] public section

open Complex Filter Topology Real QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The linear Taylor coefficient of the finite dotted integral `F = setDI3F` forced by the
relation `I3Rel` and the `ε ^ 1` coefficient of `I₃` (Laporta 2001, eq. (19)). -/
noncomputable def setEI3F1 : ℂ :=
  2 / 15 * (π : ℂ) ^ (4 : ℕ) - 14 / 3 * (π : ℂ) ^ (2 : ℕ) * (zeta3 : ℂ) + 39 * (zeta5 : ℂ)

/-- `(relation at the Laurent polynomials - 16 (1 - 2ε)² (1 - 3ε) L₃ᵉ) / ε²`, with
`F = π⁴/15 + F₁ ε` (by polynomial expansion). -/
noncomputable def i3eWireP (ε : ℂ) : ℂ :=
  (2048 * (Li 4 (1 / 2) : ℂ) + 256 / 3 * (Real.log 2 : ℂ) ^ 4
    - 256 / 3 * (Real.log 2 : ℂ) ^ 2 * (π : ℂ) ^ 2 - 512 * (Real.log 2 : ℂ) * (π : ℂ) ^ 2
    - 448 / 9 * (π : ℂ) ^ 4 + 448 * (π : ℂ) ^ 2 * (zeta3 : ℂ) + 1792 / 3 * (π : ℂ) ^ 2
    + 11072 / 3 * (zeta3 : ℂ) - 4128 * (zeta5 : ℂ) + 304 / 3) +
  (-9216 * (Li 4 (1 / 2) : ℂ) - 384 * (Real.log 2 : ℂ) ^ 4
    + 384 * (Real.log 2 : ℂ) ^ 2 * (π : ℂ) ^ 2 + 7424 / 3 * (Real.log 2 : ℂ) * (π : ℂ) ^ 2
    + 3148 / 15 * (π : ℂ) ^ 4 - 1792 * (π : ℂ) ^ 2 * (zeta3 : ℂ) - 75488 / 27 * (π : ℂ) ^ 2
    - 150488 / 9 * (zeta3 : ℂ) + 16704 * (zeta5 : ℂ) + 14234905 / 7776) * ε +
  (13312 * (Li 4 (1 / 2) : ℂ) + 1664 / 3 * (Real.log 2 : ℂ) ^ 4
    - 1664 / 3 * (Real.log 2 : ℂ) ^ 2 * (π : ℂ) ^ 2
    - 11776 / 3 * (Real.log 2 : ℂ) * (π : ℂ) ^ 2 - 11308 / 45 * (π : ℂ) ^ 4
    + 1792 * (π : ℂ) ^ 2 * (zeta3 : ℂ) + 113728 / 27 * (π : ℂ) ^ 2 + 218056 / 9 * (zeta3 : ℂ)
    - 17472 * (zeta5 : ℂ) - 43131973 / 3888) * ε ^ 2 +
  (-6144 * (Li 4 (1 / 2) : ℂ) - 256 * (Real.log 2 : ℂ) ^ 4
    + 256 * (Real.log 2 : ℂ) ^ 2 * (π : ℂ) ^ 2 + 2048 * (Real.log 2 : ℂ) * (π : ℂ) ^ 2
    + 184 / 3 * (π : ℂ) ^ 4 - 18176 / 9 * (π : ℂ) ^ 2 - 33296 / 3 * (zeta3 : ℂ)
    + 1152 * (zeta5 : ℂ) + 2205805 / 162) * ε ^ 3

theorem i3eWire_key {ε : ℂ} (h : ε ≠ 0) :
    -32 * (1 - 2 * ε) ^ 2 * ((π : ℂ) ^ 4 / 15 + setEI3F1 * ε) +
      4 * (1 - ε) * (2 - 3 * ε) * (1 - 2 * ε) * (setDLaurentI13 ε - setDLaurentI14 ε)
      - (3 - 4 * ε) * (2 - 3 * ε) * (1 - 2 * ε) * setDLaurentI12 ε
      + 2 * (1 - ε) ^ 3 * setDLaurentI18 ε =
    16 * (1 - 2 * ε) ^ 2 * (1 - 3 * ε) * setELaurentI3 ε + ε ^ 2 * i3eWireP ε := by
  simp only [setELaurentI3, setEI3EpsOne, laportaC2, setDLaurentI3, setDLaurentI12,
    setDLaurentI13, setDLaurentI14, setDLaurentI18, setEI3F1, i3eWireP]
  field_simp
  ring

/-- **Stage 1.** The set (e) input for `I₃` from the relation, `F(0)`, `F'(0)` and the set (d)
expansions of `I₁₂, I₁₃, I₁₄, I₁₈`. -/
theorem hasTruncLaurent_setEI3_of_rel {M : SetDMasters} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hF0 : F 0 = (π : ℂ) ^ 4 / 15) (hF1 : deriv F 0 = setEI3F1) (hrel : M.I3Rel F)
    (h12 : HasTruncLaurent M.I12 setDLaurentI12 3)
    (h13 : HasTruncLaurent M.I13 setDLaurentI13 3)
    (h14 : HasTruncLaurent M.I14 setDLaurentI14 3)
    (h18 : HasTruncLaurent M.I18 setDLaurentI18 3) :
    HasTruncLaurent M.I3 setELaurentI3 2 := by
  obtain ⟨R12, hR12, e12⟩ := h12
  obtain ⟨R13, hR13, e13⟩ := h13
  obtain ⟨R14, hR14, e14⟩ := h14
  obtain ⟨R18, hR18, e18⟩ := h18
  -- `F = F 0 + ε F'(0) + ε² T` with `T = dslope (dslope F 0) 0` analytic at `0`
  obtain ⟨p, hp⟩ := hF
  have hS : AnalyticAt ℂ (dslope F 0) 0 := ⟨_, hp.has_fpower_series_dslope_fslope⟩
  obtain ⟨q, hq⟩ := hS
  have hT : AnalyticAt ℂ (dslope (dslope F 0) 0) 0 := ⟨_, hq.has_fpower_series_dslope_fslope⟩
  set T := dslope (dslope F 0) 0 with hTdef
  have hS0 : dslope F 0 0 = setEI3F1 := by rw [dslope_same, hF1]
  refine ⟨fun ε => (i3eWireP ε - 32 * (1 - 2 * ε) ^ 2 * T ε +
    ε * (4 * (1 - ε) * (2 - 3 * ε) * (1 - 2 * ε) * (R13 ε - R14 ε)
      - (3 - 4 * ε) * (2 - 3 * ε) * (1 - 2 * ε) * R12 ε + 2 * (1 - ε) ^ 3 * R18 ε)) /
    (16 * (1 - 2 * ε) ^ 2 * (1 - 3 * ε)), ?_, ?_⟩
  · have hP : AnalyticAt ℂ i3eWireP 0 := by unfold i3eWireP; fun_prop
    exact AnalyticAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hDev : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (16 * (1 - 2 * ε) ^ 2 * (1 - 3 * ε) : ℂ) ≠ 0 :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  filter_upwards [hrel, e12, e13, e14, e18, hDev, self_mem_nhdsWithin] with
    ε hr h12 h13 h14 h18 hD h0
  have h0 : ε ≠ 0 := h0
  have hFe : F ε = (π : ℂ) ^ 4 / 15 + setEI3F1 * ε + ε ^ 2 * T ε := by
    have h1 := sub_smul_dslope F 0 ε
    have h2 := sub_smul_dslope (dslope F 0) 0 ε
    rw [sub_zero, smul_eq_mul, hF0] at h1
    rw [sub_zero, smul_eq_mul, hS0] at h2
    linear_combination -h1 - ε * h2
  have key := i3eWire_key h0
  have hc : ∀ a : ℂ, 16 * (1 - 2 * ε) ^ 2 * (1 - 3 * ε) *
      (ε ^ 2 * (a / (16 * (1 - 2 * ε) ^ 2 * (1 - 3 * ε)))) = ε ^ 2 * a := fun a => by
    rw [mul_left_comm, mul_div_cancel₀ _ hD]
  rw [h12, h13, h14, h18, hFe] at hr
  apply mul_left_cancel₀ hD
  rw [hr]
  conv_rhs => rw [mul_add, hc]
  linear_combination key

end QED.ThreeLoopE
