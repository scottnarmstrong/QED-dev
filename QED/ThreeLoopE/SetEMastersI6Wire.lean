/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4Def

/-!
# Probe: set (e), master `I6` through `ε ^ 1` via a finite dotted integral (packet sete-i6)

LR96 (Phys. Lett. B 379 (1996) 283, eq. (9) and the list before eq. (14)) define
`I6 = ((-i)/π^(n-2))³ ∫ 1/(D₁ D₃ D₅ D₆ D₇ D₈)`. Its square-free version diverges like `ε⁻³`. The
integral `F6` with `D₃` squared (Kira `f3c[1,1,1,1,0,2,0,1,0]`), divided by `C(ε)`, is finite, and
    the
Kira reduction of family `f3c` (offline, `plans/sete-notes/kira-i67`, r 8 s 1, transported to LR
normalization with the sign `(-1)^(Σν)`) gives the relation `SetEMasters.I6Rel` below. Inserted
into the
LR96/L01 expansions, all poles of `F6` cancel exactly and
`F6(0) = 4 / 45 * π ^ 4 = 8.658585869689…`,
`F6'(0) = 8 / 45 * π ^ 4 - 2 / 3 * π ^ 2 * ζ₃ + 2 * ζ₅ = 11.48180984848…`
(`plans/sete-notes/i67rel.py`). Quadrature of `i6DotInt 0` (`f67_num.py`) converges to `F6(0)`.
-/

@[expose] public section

open MeasureTheory Set Complex Filter Topology Real QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The first Symanzik polynomial of `I6`, parameters `a, b, c, l, m, n` on `D₁, D₃, D₅, D₆, D₇,
D₈`. -/
def i6U (a b c l m n : ℝ) : ℝ :=
  a * b * c + a * b * m + a * b * n + a * c * m + a * m * n + b * c * l + b * c * m + b * l * m +
    b * l * n + b * m * n + c * l * m + l * m * n

/-- The second Symanzik polynomial of `I6` on shell (`p² = -1`), same parameter order. -/
def i6F (a b c l m n : ℝ) : ℝ :=
  a ^ 2 * b * c + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * m + a ^ 2 * m * n + a * b ^ 2 * c +
    a * b ^ 2 * m + a * b ^ 2 * n + a * b * c ^ 2 + 2 * a * b * c * m + 2 * a * b * m * n + a * c
    ^ 2 * m +
    b ^ 2 * c * l + b ^ 2 * c * m + b ^ 2 * l * m + b ^ 2 * l * n + b ^ 2 * m * n + b * c ^ 2 * l +
    b * c ^ 2 * m + 2 * b * c * l * m + c ^ 2 * l * m

/-- The projective integral of the dotted `I6` (`D₃` squared, parameter `b`): the Feynman
formula with `N = 7`, `L = 3`, `d = 4 - 2ε` gives the weight `b U^(-1+4ε) F^(-1-3ε)` on the
    simplex. -/
noncomputable def i6DotInt (ε : ℂ) : ℂ :=
  ∫ x in i4Dom,
    let (a, b, c, l, m) := x
    let n := 1 - (a + b + c + l + m)
    ((b : ℝ) : ℂ) * (i6U a b c l m n : ℂ) ^ (-1 + 4 * ε) * (i6F a b c l m n : ℂ) ^ (-1 - 3 * ε)

/-- The dotted `I6` in the LR96 normalization: `π^(3ε) Γ(1 + 3ε) ∫ b U^(-1+4ε) F^(-1-3ε)`. -/
noncomputable def lr96I6Dot (ε : ℂ) : ℂ :=
  QED.DimReg.lr96LoopFactor (4 - 2 * ε) ^ 3 * (Gamma (1 + 3 * ε) * i6DotInt ε)

/-- The finite integral `F6 = (dotted I6) / C`. -/
noncomputable def setEI6F (ε : ℂ) : ℂ := lr96I6Dot ε / lr96C ε

/-- **The IBP relation of `I6`** with the finite dotted integral (cleared of denominators). -/
def SetEMasters.I6Rel (M : SetEMasters) (F : ℂ → ℂ) : Prop :=
  ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ((384 - 768 * ε) * (4 * ε - 1)^2) * F ε =
    (-384 * (2 * ε - 1)^2 * (3 * ε - 1) * (4 * ε - 1)) * M.I6 ε
      + ((64 - 128 * ε) * (3 * ε - 2) * (4 * ε - 3) * (4 * ε - 1)) * M.I17 ε
      + ((2 * ε - 1) * (3 * ε - 2) * (8 * ε - 1) * (48 * ε - 48)) * M.I14 ε
      + ((12 - 24 * ε) * (3 * ε - 2) * (4 * ε - 3) * (4 * ε - 1)) * M.I12 ε
      + (-168 * (ε - 1)^3 * (4 * ε - 1)) * M.I18 ε

noncomputable def setEI6F0 : ℂ := 4 / 45 * (π : ℂ) ^ 4

noncomputable def setEI6F1 : ℂ :=
  8 / 45 * (π : ℂ) ^ 4 - 2 / 3 * (π : ℂ) ^ 2 * (zeta3 : ℂ) + 2 * (zeta5 : ℂ)

/-- `(K (F₀ + F₁ ε) - Σ aₖ Lₖ - a6 L6) / ε²` (sympy, `plans/sete-notes/i67wire.py`). -/
noncomputable def i6WireP (ε : ℂ) : ℂ :=
  ε^4 * (98304 * (π : ℂ)^2 * (Real.log 2 : ℂ) - 267776 * (zeta3 : ℂ) - 110592 * (zeta5 : ℂ) -
      290816 * (π : ℂ)^2 / 3 + 5376 * (π : ℂ)^4 / 5 + 17743964 / 27) + ε^3 * (-212992 * (π : ℂ)^2
      * (Real.log 2 : ℂ) + 12288 * (π : ℂ)^2 * (zeta3 : ℂ) + 1960768 * (zeta3 : ℂ) / 3 + 216576 *
      (zeta5 : ℂ) - 38432 * (π : ℂ)^4 / 5 + 8546387 / 81 + 2372608 * (π : ℂ)^2 / 9) + ε^2 *
      (165888 * (π : ℂ)^2 * (Real.log 2 : ℂ) - 1569632 * (zeta3 : ℂ) / 3 - 11264 * (π : ℂ)^2 *
      (zeta3 : ℂ) - 162048 * (zeta5 : ℂ) - 2093312 * (π : ℂ)^2 / 9 - 251581681 / 324 + 91984 * (π
      : ℂ)^4 / 15) + ε * (-54272 * (π : ℂ)^2 * (Real.log 2 : ℂ) + 3072 * (π : ℂ)^2 * (zeta3 : ℂ) +
      481568 * (zeta3 : ℂ) / 3 + 48384 * (zeta5 : ℂ) - 6992 * (π : ℂ)^4 / 5 + 225699815 / 648 +
      736448 * (π : ℂ)^2 / 9) + 6144 * (π : ℂ)^2 * (Real.log 2 : ℂ) - 43264 * (zeta3 : ℂ) / 3 -
      256 * (π : ℂ)^2 * (zeta3 : ℂ) - 3840 * (zeta5 : ℂ) - 86944 * (π : ℂ)^2 / 9 - 2405156 / 81 +
      896 * (π : ℂ)^4 / 15

theorem i6Wire_key {ε : ℂ} (h : ε ≠ 0) :
    ((384 - 768 * ε) * (4 * ε - 1)^2) * (setEI6F0 + setEI6F1 * ε)
      - ((64 - 128 * ε) * (3 * ε - 2) * (4 * ε - 3) * (4 * ε - 1)) * setELaurentI17 ε
      - ((2 * ε - 1) * (3 * ε - 2) * (8 * ε - 1) * (48 * ε - 48)) * setDLaurentI14 ε
      - ((12 - 24 * ε) * (3 * ε - 2) * (4 * ε - 3) * (4 * ε - 1)) * setDLaurentI12 ε
      - (-168 * (ε - 1)^3 * (4 * ε - 1)) * setDLaurentI18 ε =
    (-384 * (2 * ε - 1)^2 * (3 * ε - 1) * (4 * ε - 1)) * setELaurentI6 ε + ε ^ 2 * i6WireP ε := by
  simp only [setELaurentI6, laportaC1, setELaurentI17, setDLaurentI12, setDLaurentI14,
    setDLaurentI18, setEI6F0, setEI6F1, i6WireP]
  field_simp
  ring

/-- **Stage 1.** The set (e) input for `I6` from its relation, `F(0)`, `F'(0)` and the expansions
of the
lower masters. -/
theorem hasTruncLaurent_setEI6_of_rel {M : SetEMasters} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hF0 : F 0 = setEI6F0) (hF1 : deriv F 0 = setEI6F1) (hrel : M.I6Rel F)
    (h17 : HasTruncLaurent M.I17 setELaurentI17 2)
    (h14 : HasTruncLaurent M.I14 setDLaurentI14 3)
    (h12 : HasTruncLaurent M.I12 setDLaurentI12 3)
    (h18 : HasTruncLaurent M.I18 setDLaurentI18 3) :
    HasTruncLaurent M.I6 setELaurentI6 2 := by
  obtain ⟨R17, hR17, e17⟩ := h17
  obtain ⟨R14, hR14, e14⟩ := h14
  obtain ⟨R12, hR12, e12⟩ := h12
  obtain ⟨R18, hR18, e18⟩ := h18
  obtain ⟨p, hp⟩ := hF
  have hS : AnalyticAt ℂ (dslope F 0) 0 := ⟨_, hp.has_fpower_series_dslope_fslope⟩
  obtain ⟨q, hq⟩ := hS
  have hT : AnalyticAt ℂ (dslope (dslope F 0) 0) 0 := ⟨_, hq.has_fpower_series_dslope_fslope⟩
  set T := dslope (dslope F 0) 0 with hTdef
  have hS0 : dslope F 0 0 = setEI6F1 := by rw [dslope_same, hF1]
  refine ⟨fun ε => (i6WireP ε + ((384 - 768 * ε) * (4 * ε - 1)^2) * T ε - ((64 - 128 * ε) * (3 * ε
      - 2) * (4 * ε - 3) * (4 * ε - 1)) * R17 ε - ε * (((2 * ε - 1) * (3 * ε - 2) * (8 * ε - 1) *
      (48 * ε - 48)) * R14 ε + ((12 - 24 * ε) * (3 * ε - 2) * (4 * ε - 3) * (4 * ε - 1)) * R12 ε +
      (-168 * (ε - 1)^3 * (4 * ε - 1)) * R18 ε)) /
    (-384 * (2 * ε - 1)^2 * (3 * ε - 1) * (4 * ε - 1)), ?_, ?_⟩
  · have hP : AnalyticAt ℂ i6WireP 0 := by unfold i6WireP; fun_prop
    exact AnalyticAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hDev : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (-384 * (2 * ε - 1)^2 * (3 * ε - 1) * (4 * ε - 1) : ℂ) ≠ 0 :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  filter_upwards [hrel, e17, e14, e12, e18, hDev, self_mem_nhdsWithin] with ε hr h17 h14 h12 h18
      hD h0
  have h0 : ε ≠ 0 := h0
  have hFe : F ε = setEI6F0 + setEI6F1 * ε + ε ^ 2 * T ε := by
    have h1 := sub_smul_dslope F 0 ε
    have h2 := sub_smul_dslope (dslope F 0) 0 ε
    rw [sub_zero, smul_eq_mul, hF0] at h1
    rw [sub_zero, smul_eq_mul, hS0] at h2
    linear_combination -h1 - ε * h2
  have key := i6Wire_key h0
  have hc : ∀ x : ℂ, (-384 * (2 * ε - 1)^2 * (3 * ε - 1) * (4 * ε - 1)) * (ε ^ 2 * (x / (-384 * (2
      * ε - 1)^2 * (3 * ε - 1) * (4 * ε - 1)))) = ε ^ 2 * x := fun x => by
    rw [mul_left_comm, mul_div_cancel₀ _ hD]
  rw [h17, h14, h12, h18, hFe] at hr
  apply mul_left_cancel₀ hD
  rw [mul_add, hc]
  linear_combination -hr + key

end QED.ThreeLoopE
