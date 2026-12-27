/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartMassValue
public import QED.FourLoop.SetOneD.Num.Statement
import QED.FourLoop.SetOneD.Num.StartTadpole
import QED.Polylog.Basic
import QED.ThreeLoopD.SetDMastersGamma2
import QED.ThreeLoopD.SetDMastersI15Final
import QED.ThreeLoopE.SetECtMasters
import QED.ThreeLoopE.SetECertF1aS0
import QED.ThreeLoopE.SetECertF1aS1
import QED.ThreeLoopE.SetECertF2aS0
import QED.ThreeLoopE.SetECertF2bS0
import Mathlib.Tactic.FieldSimp

/-!
# The two-loop mass constant near four dimensions

The mass constants of one and two loops are reduced to the unit tadpole and the two on-shell
sunrises. With the expansions of these integrals this gives, for `d → 4`,

`massTwoValue d / Γ(3 - d / 2) ^ 2 = (9 / 8) / (4 - d) ^ 2 + (45 / 32) / (4 - d) + shiftFinite`

up to a function with the limit zero (`massTwo_limit`), where
`shiftFinite = 199 / 128 - 5 π² / 16 + π² log 2 / 2 - 3 ζ(3) / 4`.

* `massOne_eq`: the one-loop constant is `shiftAt d - shiftRat d`, up to the normalization.
* `ShiftMatch ρ`: the last factor of the subtraction with the function `ρ` has the same limit
  behaviour as the two-loop mass constant. This is a hypothesis here.
* `factorLimit_of_match`: `ShiftMatch ρ` implies `FactorLimit ρ (9 / 8) (45 / 32) shiftFinite`.
-/

public section

open Filter Topology QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont QED.Algebra.IBPCert
open QED.ThreeLoopD QED.ThreeLoopE QED.ThreeLoopE.SetECert
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num

/-! ### The reduction -/

private theorem irr_factor {d : ℂ} (hd : Irr d) (a b : ℚ) (ha : a ≠ 0 := by norm_num) :
    (a : ℂ) * d - b ≠ 0 := fun h => hd (b / a) (by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  field_simp
  linear_combination h)

/-- The one-loop mass constant is a multiple of the tadpole. -/
theorem massOneValue_eq {d : ℂ} (hd : Irr d) :
    massOneValue d = -((d - 1) * (d - 2) / (2 * (d - 3))) * ctTFacet.one d := by
  have h3 := irr_factor hd 1 3
  push_cast at h3
  rw [one_mul] at h3
  have hq : Poly.eval d f1aS0Den = d - 3 := by
    simp only [f1aS0Den, Poly.eval]
    push_cast
    ring
  have h := f1aS0_reduction_of_den d (by rwa [hq]) f1aVal (f1aVal_ibpHolds hd)
    (f1aVal_zeroSectors hd)
  rw [massOneValue, setETargetValue, h, hq]
  simp only [f1aS0Masters, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Poly.eval]
  have e := f1aVal_T hd
  simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Nat.cast_one] at e ⊢
  rw [e]
  push_cast
  field_simp
  ring

/-- The one-loop mass constant with a mass insertion is a multiple of the tadpole. -/
theorem massOneValue'_eq {d : ℂ} (hd : Irr d) :
    massOneValue' d = -((d - 1) * (d - 2) ^ 2 / (2 * (d - 3))) * ctTFacet.one d := by
  have h3 := irr_factor hd 1 3
  have h4 := irr_factor hd 1 4
  push_cast at h3 h4
  rw [one_mul] at h3 h4
  have hq : Poly.eval d f1aS1Den = 2 * (d - 3) * (d - 4) := by
    simp only [f1aS1Den, Poly.eval]
    push_cast
    ring
  have h := f1aS1_reduction_of_den d (by rw [hq]; simp [h3, h4]) f1aVal (f1aVal_ibpHolds hd)
    (f1aVal_zeroSectors hd)
  rw [massOneValue', setETargetValue, h, hq]
  simp only [f1aS1Masters, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Poly.eval]
  have e := f1aVal_T hd
  simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Nat.cast_one] at e ⊢
  rw [e]
  push_cast
  field_simp
  ring

/-- The factors of the denominators do not vanish at irrational dimensions `4 - 2 ε`. -/
private theorem denominators_ne {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    ε ≠ 0 ∧ ε - 1 ≠ 0 ∧ 2 * ε - 1 ≠ 0 ∧ 4 * ε - 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact hd 4 (by simp)
  · exact fun h => hd 2 (by push_cast; linear_combination -2 * h)
  · exact fun h => hd 3 (by push_cast; linear_combination -h)
  · exact fun h => hd (7 / 2) (by push_cast; linear_combination -h / 2)

private theorem reduction_f2a {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    setETargetValue f2a f2aS0Target f2aVal (4 - 2 * ε) =
      -(3 * (ε - 1) ^ 3 * (2 * ε + 1) * (4 * ε - 1) / (ε ^ 2 * (2 * ε - 1) ^ 2)) *
          ctTTFacet.one (4 - 2 * ε) +
        4 * (8 * ε ^ 5 - 14 * ε ^ 4 + ε ^ 3 + 15 * ε ^ 2 - 11 * ε + 2) /
          (ε * (2 * ε - 1) * (4 * ε - 1)) * ctS0Facet.one (4 - 2 * ε) -
        (ε + 1) * (2 * ε - 1) * (2 * ε ^ 2 - ε - 2) / ε ^ 2 * ctS3Facet.one (4 - 2 * ε) := by
  obtain ⟨h0, h1, h2, h4⟩ := denominators_ne hd
  have hq : Poly.eval (4 - 2 * ε) f2aS0Den =
      -32 * ε ^ 2 * (2 * ε - 1) ^ 2 * (4 * ε - 1) := by
    simp only [f2aS0Den, Poly.eval]
    push_cast
    ring
  have h := f2aS0_reduction_of_den (4 - 2 * ε) (by rw [hq]; simp [h0, h2, h4]) f2aVal
    (f2aVal_ibpHolds hd) (f2aVal_zeroSectors hd) (f2aVal_symHoldsAt hd (by decide +kernel))
  rw [setETargetValue, h, hq]
  simp only [f2aS0Masters, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Poly.eval]
  have e1 := f2aVal_TT hd
  have e2 := f2aVal_S0 hd
  have e3 := f2aVal_S3 hd
  simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Nat.cast_one] at e1 e2 e3 ⊢
  rw [e1, e2, e3]
  push_cast
  field_simp
  ring

private theorem reduction_f2b {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    setETargetValue f2b f2bS0Target f2bVal (4 - 2 * ε) =
      -(2 * (ε - 1) ^ 2 * (2 * ε - 3) ^ 2 / (2 * ε - 1)) * ctTTFacet.one (4 - 2 * ε) +
        2 * (2 * ε - 3) * (4 * ε ^ 2 - ε - 1) / (4 * ε - 1) * ctS0Facet.one (4 - 2 * ε) := by
  obtain ⟨h0, h1, h2, h4⟩ := denominators_ne hd
  have hq : Poly.eval (4 - 2 * ε) f2bS0Den = -16 * ε * (2 * ε - 1) * (4 * ε - 1) := by
    simp only [f2bS0Den, Poly.eval]
    push_cast
    ring
  have h := f2bS0_value hd (by rw [hq]; simp [h0, h2, h4])
  rw [h, hq]
  simp only [f2bS0Masters, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Poly.eval]
  have e1 := f2bVal_TT hd
  have e2 := f2bVal_S0 hd
  simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Nat.cast_one] at e1 e2 ⊢
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-- **The mass constant of two loops** in terms of the tadpole and the two on-shell sunrises. -/
theorem massTwoBare_eq {ε : ℂ} (hd : Irr (4 - 2 * ε)) :
    massTwoBare (4 - 2 * ε) =
      -((ε - 1) ^ 2 * (16 * ε ^ 5 - 56 * ε ^ 4 + 84 * ε ^ 3 - 36 * ε ^ 2 - 9 * ε + 3) /
          (2 * ε ^ 2 * (2 * ε - 1) ^ 2)) * ctTTFacet.one (4 - 2 * ε) +
        (ε - 1) * (8 * ε ^ 3 - 6 * ε ^ 2 - 5 * ε + 4) / (ε * (2 * ε - 1)) *
          ctS0Facet.one (4 - 2 * ε) -
        (ε + 1) * (2 * ε - 1) * (2 * ε ^ 2 - ε - 2) / (2 * ε ^ 2) *
          ctS3Facet.one (4 - 2 * ε) := by
  obtain ⟨h0, h1, h2, h4⟩ := denominators_ne hd
  rw [massTwoBare, reduction_f2a hd, reduction_f2b hd]
  generalize hu : 2 * ε - 1 = u at h2 ⊢
  generalize hw : 4 * ε - 1 = w at h4 ⊢
  field_simp
  subst hu hw
  ring

/-! ### The expansion -/

/-- The polynomial in the remainder of the expansion. The arguments `p, a₁, a₂, b₀, b₁` are
the constants in the expansions of the two sunrises, `r, r₁` are the remainders of these. -/
private noncomputable def massRest (p a₁ a₂ b₀ b₁ r r₁ ε : ℂ) : ℂ :=
  768 * r * ε ^ 8 +
    (768 * a₂ - 1536 * r - 1536 * r₁) * ε ^ 7 +
    (768 * a₁ - 1536 * a₂ - 1536 * b₁ - 384 * r + 4992 * r₁) * ε ^ 6 +
    (-1536 * a₁ - 384 * a₂ - 1536 * b₀ + 4992 * b₁ + 1024 * p + 2304 * r - 4992 * r₁ +
      13200) * ε ^ 5 +
    (-384 * a₁ + 2304 * a₂ + 4992 * b₀ - 4992 * b₁ - 2560 * p - 912 * r - 96 * r₁ -
      21120) * ε ^ 4 +
    (2304 * a₁ - 912 * a₂ - 4992 * b₀ - 96 * b₁ + 1152 * p - 672 * r + 3264 * r₁ - 9432) * ε ^ 3 +
    (-912 * a₁ - 672 * a₂ - 96 * b₀ + 3264 * b₁ + 1408 * p + 528 * r - 2016 * r₁ +
      19248) * ε ^ 2 +
    (-288 * a₁ + 528 * a₂ + 1728 * b₀ - 2016 * b₁ - 1376 * p - 96 * r + 384 * r₁ + 285) * ε +
    (144 * a₁ - 96 * a₂ - 480 * b₀ + 384 * b₁ + 320 * p - 4404)

/-- The expansion as an identity of rational functions. -/
private theorem mass_algebra {p a₁ a₂ b₀ b₁ r r₁ ε : ℂ} (h0 : ε ≠ 0) (h1 : ε - 1 ≠ 0)
    (h2 : 2 * ε - 1 ≠ 0) {X Y : ℂ}
    (hX : X = 3 / 2 * ε⁻¹ ^ 3 + 23 / 4 * ε⁻¹ ^ 2 + 105 / 8 * ε⁻¹ + (4 / 3 * p + 275 / 16) +
      a₁ * ε + a₂ * ε ^ 2 + ε ^ 3 * r)
    (hY : Y = 1 / 2 * ε⁻¹ ^ 3 + 7 / 4 * ε⁻¹ ^ 2 + (1 / 3 * p + 25 / 8) * ε⁻¹ + b₀ + b₁ * ε +
      ε ^ 2 * r₁) :
    (-(-((ε - 1) ^ 2 * (16 * ε ^ 5 - 56 * ε ^ 4 + 84 * ε ^ 3 - 36 * ε ^ 2 - 9 * ε + 3) /
          (2 * ε ^ 2 * (2 * ε - 1) ^ 2)) * (1 / (ε * (ε - 1))) ^ 2 +
        (ε - 1) * (8 * ε ^ 3 - 6 * ε ^ 2 - 5 * ε + 4) / (ε * (2 * ε - 1)) *
          (ε * (ε - 1) * Y) -
        (ε + 1) * (2 * ε - 1) * (2 * ε ^ 2 - ε - 2) / (2 * ε ^ 2) * (ε * (ε - 1) * X)) +
      (2 * ε - 3) / (ε * (2 * ε - 1)) *
        (-(2 * (ε - 1) * (2 * ε - 3)) / (ε * (2 * ε - 1)))) / 16 =
      9 / 32 / ε ^ 2 + 45 / 64 / ε + (-a₁ / 16 + b₀ / 4 + p / 48 + 269 / 512) +
        ε * massRest p a₁ a₂ b₀ b₁ r r₁ ε / (1536 * (2 * ε - 1) ^ 2) := by
  subst hX hY
  rw [massRest]
  generalize hu : 2 * ε - 1 = u at h2 ⊢
  field_simp
  subst hu
  ring

/-- **The finite part** of the two-loop mass constant at `d = 4`. -/
@[expose] noncomputable def shiftFinite : ℝ :=
  199 / 128 - 5 / 16 * Real.pi ^ 2 + 1 / 2 * (Real.pi ^ 2 * Real.log 2) -
    3 / 4 * (riemannZeta 3).re

/-- The variable `ε` of the dimension `d = 4 - 2 ε`. -/
private noncomputable def epsOf (d : ℝ) : ℂ := (4 - d) / 2

private theorem epsOf_tendsto : Tendsto epsOf toFour (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous epsOf := by unfold epsOf; fun_prop
    have h4 := h.tendsto 4
    rw [show epsOf 4 = 0 by simp [epsOf]] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  · filter_upwards [toFour_dims] with d hd h
    have h : ((4 - d : ℝ) : ℂ) / 2 = 0 := by push_cast; exact h
    have h' : (4 - d : ℝ) = 0 := by
      exact_mod_cast (div_eq_zero_iff.1 h).resolve_right two_ne_zero
    linarith [hd.2.1]

private theorem dim_eq (d : ℝ) : (d : ℂ) = 4 - 2 * epsOf d := by rw [epsOf]; ring

theorem irr_of_dims {d : ℝ} (hd : d ∈ Dims) : Irr (d : ℂ) := fun q h =>
  hd.2.2 ⟨q, by exact_mod_cast h.symm⟩

private theorem gamma_eq {d : ℝ} (hd : d ∈ Dims) :
    (loopGamma d : ℂ) ≠ 0 ∧ (loopGamma d : ℂ) = Complex.Gamma (1 + epsOf d) ∧
      ctTFacet.one d = loopGamma d * (1 / (epsOf d * (epsOf d - 1))) := by
  have hi := irr_of_dims hd
  rw [dim_eq] at hi
  obtain ⟨h0, h1, -⟩ := denominators_ne hi
  have hG : (loopGamma d : ℂ) = Complex.Gamma (1 + epsOf d) := by
    rw [loopGamma, ← Complex.Gamma_ofReal, epsOf]
    congr 1
    push_cast
    ring
  refine ⟨?_, hG, ?_⟩
  · rw [loopGamma]
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith [hd.2.1])).ne'
  · rw [tadpole_value (irr_of_dims hd) (by linarith [hd.1]) hd.2.1, hG,
      show (1 : ℂ) - d / 2 = epsOf d - 1 by rw [epsOf]; ring, add_comm,
      Complex.Gamma_add_one _ h0]
    have h := Complex.Gamma_add_one _ h1
    rw [sub_add_cancel] at h
    rw [h]
    field_simp

/-- **The one-loop mass constant** in the normalization of `massOne` is `shiftAt d - shiftRat d`
times the factor `Γ(3 - d / 2)`. -/
theorem massOne_eq {d : ℝ} (hd : d ∈ Dims) :
    -massOneValue d / 4 / loopGamma d = ((shiftAt d - shiftRat d : ℝ) : ℂ) := by
  obtain ⟨hG, -, hT⟩ := gamma_eq hd
  have hi := irr_of_dims hd
  have h3 := irr_factor hi 1 3
  have hi' := hi
  rw [dim_eq] at hi'
  obtain ⟨h0, h1, -⟩ := denominators_ne hi'
  rw [shiftAt_sub (by linarith [hd.1]) hd.2.1, massOneValue_eq hi, hT]
  have h4 : (4 - d : ℂ) ≠ 0 := fun h => h0 (by rw [epsOf, h, zero_div])
  have h2 : (d - 2 : ℂ) ≠ 0 := fun h => h1 (by rw [epsOf]; linear_combination -h / 2)
  push_cast at h3 ⊢
  rw [one_mul] at h3
  rw [show epsOf d * (epsOf d - 1) = -((4 - d) * (d - 2)) / 4 by rw [epsOf]; ring]
  field_simp

/-- **The expansion of the two-loop mass constant** at `d = 4`. -/
theorem massTwo_limit : Tendsto (fun d : ℝ => massTwoValue d / (loopGamma d : ℂ) ^ 2 -
    9 / 8 / (4 - d) ^ 2 - 45 / 32 / (4 - d)) toFour (𝓝 (shiftFinite : ℂ)) := by
  obtain ⟨R, hR, eR⟩ := hasTruncLaurent_setDMasterI15
  obtain ⟨R', hR', eR'⟩ := hasTruncLaurent_setDMasterI16
  set p : ℂ := (Real.pi : ℂ) ^ 2 with hp
  set l : ℂ := (Real.log 2 : ℂ) with hl
  set z : ℂ := (QED.Polylog.zeta3 : ℂ) with hz
  set a₁ : ℂ := -8 * p * l + 28 * z + 10 * p - 567 / 32 with ha₁
  set a₂ : ℂ := 8 * l ^ 4 + 16 * p * l ^ 2 - 60 * p * l - 62 / 45 * (Real.pi : ℂ) ^ 4 +
    192 * (QED.Polylog.Li 4 (1 / 2) : ℂ) + 210 * z + 145 / 3 * p - 14917 / 64 with ha₂
  set b₀ : ℂ := 4 * z + 7 / 6 * p - 5 / 16 with hb₀
  set b₁ : ℂ := 16 / 45 * (Real.pi : ℂ) ^ 4 + 14 * z + 25 / 12 * p - 959 / 32 with hb₁
  have hz' : (shiftFinite : ℂ) = -a₁ / 16 + b₀ / 4 + p / 48 + 269 / 512 := by
    rw [shiftFinite, QED.Polylog.riemannZeta_three_re, ha₁, hb₀]
    push_cast
    ring
  have hc : ContinuousAt (fun ε : ℂ => -a₁ / 16 + b₀ / 4 + p / 48 + 269 / 512 +
      ε * massRest p a₁ a₂ b₀ b₁ (R ε) (R' ε) ε / (1536 * (2 * ε - 1) ^ 2)) 0 := by
    have h1 := hR.continuousAt
    have h2 := hR'.continuousAt
    unfold massRest
    fun_prop (disch := norm_num)
  have ht := (hc.tendsto.mono_left nhdsWithin_le_nhds).comp epsOf_tendsto
  simp only [zero_mul, zero_div, add_zero] at ht
  rw [hz']
  refine ht.congr' ?_
  filter_upwards [toFour_dims, epsOf_tendsto.eventually eR, epsOf_tendsto.eventually eR',
    epsOf_tendsto.eventually ctTS3_eq_I15, epsOf_tendsto.eventually ctTS0_eq_I16]
    with d hd hX hY h15 h16
  have hi := irr_of_dims hd
  obtain ⟨hG, hG', hT⟩ := gamma_eq hd
  have h2 : 2 < d := by linarith [hd.1]
  have e3 := ctTS3_eq hi h2
  have e0 := ctTS0_eq hi h2
  have eT := ctTT_eq hi h2
  have m1 := massOneValue_eq hi
  have m1' := massOneValue'_eq hi
  rw [dim_eq] at hi
  have m2 := massTwoBare_eq hi
  replace h15 := h15 hi
  replace h16 := h16 hi
  rw [← dim_eq] at m2 h15 h16
  rw [← hG'] at h15 h16
  obtain ⟨h0, h1, h2', -⟩ := denominators_ne hi
  rw [hT] at e3 e0 eT m1 m1'
  set ε := epsOf d with hε
  have hd' : (d : ℂ) = 4 - 2 * ε := dim_eq d
  set G : ℂ := (loopGamma d : ℂ)
  have s3 : ctS3Facet.one d = G ^ 2 * (ε * (ε - 1) * setDMasterI15 ε) := by
    rw [h15] at e3
    field_simp at e3 ⊢
    linear_combination -e3
  have s0 : ctS0Facet.one d = G ^ 2 * (ε * (ε - 1) * setDMasterI16 ε) := by
    rw [h16] at e0
    field_simp at e0 ⊢
    linear_combination -e0
  have key := mass_algebra (p := p) (a₁ := a₁) (a₂ := a₂) (b₀ := b₀) (b₁ := b₁) (r := R ε)
    (r₁ := R' ε) h0 h1 h2' (X := setDMasterI15 ε) (Y := setDMasterI16 ε)
    (by rw [hX, setDLaurentI15]) (by rw [hY, setDLaurentI16])
  have hs : massOneValue d = G * ((2 * ε - 3) / (ε * (2 * ε - 1))) := by
    rw [m1, hd', show (4 - 2 * ε - 3 : ℂ) = -(2 * ε - 1) by ring]
    field_simp
    ring
  have hs' : massOneValue' d = G * (-(2 * (ε - 1) * (2 * ε - 3)) / (ε * (2 * ε - 1))) := by
    rw [m1', hd', show (4 - 2 * ε - 3 : ℂ) = -(2 * ε - 1) by ring]
    field_simp
    ring
  have h4 : (4 : ℂ) - d = 2 * ε := by rw [hd']; ring
  simp only [Function.comp_apply, ← hε]
  rw [massTwoValue, m2, eT, s3, s0, hs, hs', h4]
  linear_combination (norm := skip) -key
  field_simp
  ring

/-! ### The hypothesis on the subtraction -/

/-- **The matching of the subtraction terms**: the last factor of the loops without subtraction
terms and the two-loop mass constant differ by a function with the limit zero. This is the only
statement about `ρ` that is used here. -/
@[expose] def ShiftMatch (ρ : ℝ → ℝ) : Prop :=
  Tendsto (fun d : ℝ => ((ρ d - shiftAt d * shiftRat d + shiftTwoInt : ℝ) : ℂ) -
    massTwoValue d / (loopGamma d : ℂ) ^ 2) toFour (𝓝 0)

/-- **The expansion of the last factor**, under the hypothesis `ShiftMatch ρ`. -/
theorem factorLimit_of_match {ρ : ℝ → ℝ} (h : ShiftMatch ρ) :
    FactorLimit ρ (9 / 8) (45 / 32) shiftFinite := by
  have h1 := (h.add massTwo_limit).sub_const (shiftFinite : ℂ)
  rw [zero_add, sub_self] at h1
  have h2 := (Complex.continuous_re.tendsto 0).comp h1
  rw [Complex.zero_re] at h2
  refine h2.congr fun d => ?_
  rw [Function.comp_apply, ← Complex.ofReal_re (factor ρ shiftFinite d 3 - _ - _)]
  congr 1
  simp only [factor, Matrix.cons_val]
  push_cast
  ring

end QED.FourLoop.QuenchedLoop.Num

end
