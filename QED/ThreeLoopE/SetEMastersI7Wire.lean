/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4Def

/-!
# Set (e), master `I7` through `ε ^ 1` via a finite dotted integral (packet sete-i7)

LR96 (Phys. Lett. B 379 (1996) 283, eq. (9) and the list before eq. (14)) define
`I7 = ((-i)/π^(n-2))³ ∫ 1/(D₂ D₄ D₅ D₆ D₇ D₈)`. Its square-free version diverges like `ε⁻³`. The
integral `F7` with `D₂` squared (Kira `f3c[1,1,1,0,2,0,1,1,0]`), divided by `C(ε)`, is finite, and
      the
Kira reduction of family `f3c` (offline, `plans/sete-notes/kira-i67`, r 8 s 1, transported to LR
normalization with the sign `(-1)^(Σν)`) gives the relation `SetEMasters.I7Rel` below. Inserted
      into the
LR96/L01 expansions, all poles of `F7` cancel exactly and
`F7(0) = π ^ 4 / 15 = 6.493939402267…`,
`F7'(0) = 2 / 15 * π ^ 4 - 6 * π ^ 2 * ζ₃ + 64 * ζ₅ = 8.168298523007…`
(`plans/sete-notes/i67rel.py`). Quadrature of `i7DotInt 0` (`f67_num.py`) converges to `F7(0)`.
-/

@[expose] public section

open MeasureTheory Set Complex Filter Topology Real QED.Polylog QED.ThreeLoopD

namespace QED.ThreeLoopE

/-- The first Symanzik polynomial of `I7`, parameters `a, b, c, l, m, n` on `D₂, D₄, D₅, D₆, D₇,
      D₈`. -/
def i7U (a b c l m n : ℝ) : ℝ :=
  a * b * c + a * b * l + a * b * m + a * b * n + a * c * l + a * c * m + a * l * n + a * m * n +
    b * c * l + b * l * m + b * l * n + c * l * m + l * m * n

/-- The second Symanzik polynomial of `I7` on shell (`p² = -1`), same parameter order. -/
def i7F (a b c l m n : ℝ) : ℝ :=
  a ^ 2 * b * c + a ^ 2 * b * l + a ^ 2 * b * m + a ^ 2 * b * n + a ^ 2 * c * l + a ^ 2 * c * m +
    a ^ 2 * l * n + a ^ 2 * m * n + a * b ^ 2 * c + a * b ^ 2 * l + a * b ^ 2 * m + a * b ^ 2 * n +
    a * b * c ^ 2 + 2 * a * b * c * l + 2 * a * b * c * m + 2 * a * b * l * n + a * c ^ 2 * l +
        a * c ^ 2 * m + b ^ 2 * c * l + b ^ 2 * l * m + b ^ 2 * l * n + b * c ^ 2 * l + 2 * b * c *
      l * m +
    c ^ 2 * l * m

/-- The projective integral of the dotted `I7` (`D₂` squared, parameter `a`): the Feynman
formula with `N = 7`, `L = 3`, `d = 4 - 2ε` gives the weight `a U^(-1+4ε) F^(-1-3ε)` on the
      simplex. -/
noncomputable def i7DotInt (ε : ℂ) : ℂ :=
  ∫ x in i4Dom,
    let (a, b, c, l, m) := x
    let n := 1 - (a + b + c + l + m)
    ((a : ℝ) : ℂ) * (i7U a b c l m n : ℂ) ^ (-1 + 4 * ε) * (i7F a b c l m n : ℂ) ^ (-1 - 3 * ε)

/-- The dotted `I7` in the LR96 normalization: `π^(3ε) Γ(1 + 3ε) ∫ a U^(-1+4ε) F^(-1-3ε)`. -/
noncomputable def lr96I7Dot (ε : ℂ) : ℂ :=
  QED.DimReg.lr96LoopFactor (4 - 2 * ε) ^ 3 * (Gamma (1 + 3 * ε) * i7DotInt ε)

/-- The finite integral `F7 = (dotted I7) / C`. -/
noncomputable def setEI7F (ε : ℂ) : ℂ := lr96I7Dot ε / lr96C ε

/-- **The IBP relation of `I7`** with the finite dotted integral (cleared of denominators). -/
def SetEMasters.I7Rel (M : SetEMasters) (F : ℂ → ℂ) : Prop :=
  ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ((3 * ε - 1) * (4 * ε - 1)^2 * (1536 * ε - 768)) * F ε =
    (768 * (2 * ε - 1)^2 * (3 * ε - 1)^2 * (4 * ε - 1)) * M.I7 ε
      + (-256 * (2 * ε - 1)^4 * (4 * ε - 1)) * M.I10 ε
      + ((2 * ε - 1)^2 * (3 * ε - 2) * (4 * ε - 1) * (128 * ε - 128)) * M.I16 ε
      + ((32 - 32 * ε) * (2 * ε - 1) * (3 * ε - 2) * (56 * ε^2 - 39 * ε + 7)) * M.I14 ε
      + ((3 * ε - 2) * (3 * ε - 1) * (4 * ε - 3) * (4 * ε - 1) * (48 * ε - 24)) * M.I12 ε
      + (336 * (ε - 1)^3 * (3 * ε - 1) * (4 * ε - 1)) * M.I18 ε

noncomputable def setEI7F0 : ℂ := (π : ℂ) ^ 4 / 15

noncomputable def setEI7F1 : ℂ :=
  2 / 15 * (π : ℂ) ^ 4 - 6 * (π : ℂ) ^ 2 * (zeta3 : ℂ) + 64 * (zeta5 : ℂ)

/-- `(K (F₀ + F₁ ε) - Σ aₖ Lₖ - a7 L7) / ε²` (sympy, `plans/sete-notes/i67wire.py`). -/
noncomputable def i7WireP (ε : ℂ) : ℂ :=
    ε^5 * (-589824 * (π : ℂ)^2 * (Real.log 2 : ℂ) + 1555456 * (zeta3 : ℂ) + 516096 * (zeta5 : ℂ) -
      32465944 / 9 - 25088 * (π : ℂ)^4 / 5 + 581632 * (π : ℂ)^2) + ε^4 * (1474560 * (π : ℂ)^2 *
      (Real.log 2 : ℂ) - 663552 * (π : ℂ)^2 * (zeta3 : ℂ) - 2904448 * (zeta3 : ℂ) + 5600256 *
      (zeta5 : ℂ) - 127675886 / 9 - 807424 * (π : ℂ)^2 + 4247872 * (π : ℂ)^4 / 45) + ε^3 *
      (-1421312 * (π : ℂ)^2 * (Real.log 2 : ℂ) + 6558272 * (zeta3 : ℂ) / 3 + 829440 * (π : ℂ)^2 *
      (zeta3 : ℂ) - 7229952 * (zeta5 : ℂ) - 6198944 * (π : ℂ)^4 / 45 + 2947712 * (π : ℂ)^2 / 9 +
      4875202427 / 162) + ε^2 * (657408 * (π : ℂ)^2 * (Real.log 2 : ℂ) - 368640 * (π : ℂ)^2 *
      (zeta3 : ℂ) - 840960 * (zeta3 : ℂ) + 3081216 * (zeta5 : ℂ) - 2141245477 / 108 + 23680 * (π :
      ℂ)^2 / 3 + 3486848 * (π : ℂ)^4 / 45) + ε * (-145408 * (π : ℂ)^2 * (Real.log 2 : ℂ) + 513088 *
      (zeta3 : ℂ) / 3 + 69120 * (π : ℂ)^2 * (zeta3 : ℂ) - 520704 * (zeta5 : ℂ) - 873376 * (π : ℂ)^4
      / 45 - 273632 * (π : ℂ)^2 / 9 + 1773304199 / 324) + 12288 * (π : ℂ)^2 * (Real.log 2 : ℂ) -
      4608 * (π : ℂ)^2 * (zeta3 : ℂ) - 15616 * (zeta3 : ℂ) + 27648 * (zeta5 : ℂ) - 546956 + 4576 *
      (π : ℂ)^2 + 27136 * (π : ℂ)^4 / 15

theorem i7Wire_key {ε : ℂ} (h : ε ≠ 0) :
    ((3 * ε - 1) * (4 * ε - 1)^2 * (1536 * ε - 768)) * (setEI7F0 + setEI7F1 * ε)
      - (-256 * (2 * ε - 1)^4 * (4 * ε - 1)) * setELaurentI10 ε
      - ((2 * ε - 1)^2 * (3 * ε - 2) * (4 * ε - 1) * (128 * ε - 128)) * setDLaurentI16 ε
      - ((32 - 32 * ε) * (2 * ε - 1) * (3 * ε - 2) * (56 * ε^2 - 39 * ε + 7)) * setDLaurentI14 ε
      - ((3 * ε - 2) * (3 * ε - 1) * (4 * ε - 3) * (4 * ε - 1) * (48 * ε - 24)) * setDLaurentI12 ε
      - (336 * (ε - 1)^3 * (3 * ε - 1) * (4 * ε - 1)) * setDLaurentI18 ε =
    (768 * (2 * ε - 1)^2 * (3 * ε - 1)^2 * (4 * ε - 1)) * setELaurentI7 ε + ε ^ 2 * i7WireP ε := by
  simp only [setELaurentI7, laportaC2, setELaurentI10, setDLaurentI16, setDLaurentI12,
    setDLaurentI14, setDLaurentI18, setEI7F0, setEI7F1, i7WireP]
  field_simp
  ring

/-- **Stage 1.** The set (e) input for `I7` from its relation, `F(0)`, `F'(0)` and the expansions
      of the
lower masters. -/
theorem hasTruncLaurent_setEI7_of_rel {M : SetEMasters} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hF0 : F 0 = setEI7F0) (hF1 : deriv F 0 = setEI7F1) (hrel : M.I7Rel F)
    (h10 : HasTruncLaurent M.I10 setELaurentI10 2)
    (h16 : HasTruncLaurent M.I16 setDLaurentI16 2)
    (h14 : HasTruncLaurent M.I14 setDLaurentI14 3)
    (h12 : HasTruncLaurent M.I12 setDLaurentI12 3)
    (h18 : HasTruncLaurent M.I18 setDLaurentI18 3) :
    HasTruncLaurent M.I7 setELaurentI7 2 := by
  obtain ⟨R10, hR10, e10⟩ := h10
  obtain ⟨R16, hR16, e16⟩ := h16
  obtain ⟨R14, hR14, e14⟩ := h14
  obtain ⟨R12, hR12, e12⟩ := h12
  obtain ⟨R18, hR18, e18⟩ := h18
  obtain ⟨p, hp⟩ := hF
  have hS : AnalyticAt ℂ (dslope F 0) 0 := ⟨_, hp.has_fpower_series_dslope_fslope⟩
  obtain ⟨q, hq⟩ := hS
  have hT : AnalyticAt ℂ (dslope (dslope F 0) 0) 0 := ⟨_, hq.has_fpower_series_dslope_fslope⟩
  set T := dslope (dslope F 0) 0 with hTdef
  have hS0 : dslope F 0 0 = setEI7F1 := by rw [dslope_same, hF1]
  refine ⟨fun ε => (i7WireP ε + ((3 * ε - 1) * (4 * ε - 1)^2 * (1536 * ε - 768)) * T ε - (-256 *
      (2 * ε - 1)^4 * (4 * ε - 1)) * R10 ε - ((2 * ε - 1)^2 * (3 * ε - 2) * (4 * ε - 1) * (128 * ε
      - 128)) * R16 ε - ε * (((32 - 32 * ε) * (2 * ε - 1) * (3 * ε - 2) * (56 * ε^2 - 39 * ε + 7))
      * R14 ε + ((3 * ε - 2) * (3 * ε - 1) * (4 * ε - 3) * (4 * ε - 1) * (48 * ε - 24)) * R12 ε +
      (336 * (ε - 1)^3 * (3 * ε - 1) * (4 * ε - 1)) * R18 ε)) /
    (768 * (2 * ε - 1)^2 * (3 * ε - 1)^2 * (4 * ε - 1)), ?_, ?_⟩
  · have hP : AnalyticAt ℂ i7WireP 0 := by unfold i7WireP; fun_prop
    exact AnalyticAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hDev : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), (768 * (2 * ε - 1)^2 * (3 * ε - 1)^2 * (4 * ε - 1) : ℂ) ≠ 0 :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  filter_upwards [hrel, e10, e16, e14, e12, e18, hDev, self_mem_nhdsWithin] with ε hr h10 h16 h14
      h12 h18 hD h0
  have h0 : ε ≠ 0 := h0
  have hFe : F ε = setEI7F0 + setEI7F1 * ε + ε ^ 2 * T ε := by
    have h1 := sub_smul_dslope F 0 ε
    have h2 := sub_smul_dslope (dslope F 0) 0 ε
    rw [sub_zero, smul_eq_mul, hF0] at h1
    rw [sub_zero, smul_eq_mul, hS0] at h2
    linear_combination -h1 - ε * h2
  have key := i7Wire_key h0
  have hc : ∀ x : ℂ, (768 * (2 * ε - 1)^2 * (3 * ε - 1)^2 * (4 * ε - 1)) * (ε ^ 2 * (x / (768 *
      (2 * ε - 1)^2 * (3 * ε - 1)^2 * (4 * ε - 1)))) = ε ^ 2 * x := fun x => by
    rw [mul_left_comm, mul_div_cancel₀ _ hD]
  rw [h10, h16, h14, h12, h18, hFe] at hr
  apply mul_left_cancel₀ hD
  rw [mul_add, hc]
  linear_combination -hr + key

end QED.ThreeLoopE
