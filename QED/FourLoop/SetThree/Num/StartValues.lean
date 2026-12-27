/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.SectorSlope
public import QED.FourLoop.SetThree.Num.Statement
public import QED.FourLoop.SetThree.Num.StartMasters
public import QED.FourLoop.SetThree.Num.StartOneLoop
public import QED.FourLoop.SetThree.Num.StartRed.B6
import QED.ThreeLoopD.SetDMastersI15Final

/-!
# Two integrals on the mass shell near `d = 4`

`S₀`, two photons and an electron, and `S₃`, three electrons to the powers 2, 2, 1, are values of
`twoLoop`. The first is a master in the table of the eleven masters, divided by a tadpole; the
second is reduced to two of them. The combinations
`omegaOf` and `sigmaOf` of the masters have the limits `π² / 6` and `3 ζ(3) / 8 - π² log 2 / 4`.
-/

@[expose] public section

open Filter Topology Set
open QED.DimReg QED.DimReg.GaussCert QED.ThreeLoopD QED.ThreeLoopE QED.Polylog
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.SetThree.Num

noncomputable section

/-! ### The variable `ε` -/

/-- `ε` with `d = 4 - 2 ε`. -/
def epsOf (d : ℝ) : ℂ := (4 - d) / 2

theorem tendsto_epsOf : Tendsto epsOf toFour (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, toFour_dims.mono fun d hd => ?_⟩
  · have h : ContinuousAt epsOf 4 := by unfold epsOf; fun_prop
    have h1 := h.tendsto
    rw [show epsOf 4 = 0 by simp [epsOf]] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · intro h
    simp only [epsOf, mem_singleton_iff, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at h
    exact irr_of_dims hd 4 (by push_cast; linear_combination -h)

/-- A relation for all `ε` near `0` holds for `d` near `4`. -/
theorem eventually_dims {p : ℝ → ℝ → ℂ → Prop}
    (h : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ d t : ℝ, 4 - 2 * ε = (d : ℂ) → Irr d → 0 < d → p d t ε) :
    ∀ᶠ d in toFour, ∀ t, p d t (epsOf d) := by
  filter_upwards [tendsto_epsOf.eventually h, toFour_dims] with d h1 h2 t
  exact h1 d t (by simp only [epsOf]; ring) (irr_of_dims h2) (by linarith [h2.1])

theorem gamma_epsOf (d : ℝ) : Complex.Gamma (1 + epsOf d) = (tadG d : ℂ) := by
  rw [tadG, ← Complex.Gamma_ofReal]
  congr 1
  simp only [epsOf]
  push_cast
  ring

theorem tadG_pos {d : ℝ} (hd : d ∈ Dims) : 0 < tadG d :=
  Real.Gamma_pos_of_pos (by linarith [hd.2.1])

/-! ### The two combinations of the masters -/

/-- The combination with the limit `π² / 6`. -/
def omegaOf (ε : ℂ) : ℂ :=
  -((1 - 2 * ε) * (4 - 6 * ε) * (2 - 6 * ε)) / (16 * (1 - 4 * ε)) *
    (ε * (ε - 1) * setDMasterI16 ε) - 1 / (4 * ε ^ 2)

/-- The integral `S₃` without the gamma functions. -/
def betaOf (ε : ℂ) : ℂ :=
  (2 * (1 - 2 * ε) * (2 - 2 * ε) * (2 - 6 * ε) * (4 - 6 * ε) * setDMasterI15 ε +
    (6 - 22 * ε) * (2 - 2 * ε) ^ 3 / (ε * (ε - 1)) ^ 3) / 1024

/-- The combination with the limit `3 ζ(3) / 8 - π² log 2 / 4`. -/
def sigmaOf (ε : ℂ) : ℂ := (-(2 * betaOf ε) + omegaOf ε / 2) / (-2 * ε)

theorem eventually_den : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ε ≠ 0 ∧ ε - 1 ≠ 0 ∧ 1 - 4 * ε ≠ 0 := by
  have h1 : ∀ᶠ ε : ℂ in 𝓝 0, ε - 1 ≠ 0 :=
    ContinuousAt.eventually_ne (g := fun ε : ℂ => ε - 1) (by fun_prop) (by norm_num)
  have h2 : ∀ᶠ ε : ℂ in 𝓝 0, 1 - 4 * ε ≠ 0 :=
    ContinuousAt.eventually_ne (g := fun ε : ℂ => 1 - 4 * ε) (by fun_prop) (by norm_num)
  filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds,
    h2.filter_mono nhdsWithin_le_nhds] with ε h3 h4 h5 using ⟨h3, h4, h5⟩

/-- The numerator after the poles cancel. -/
def omegaPoly (r ε : ℂ) : ℂ := (-960 * (Real.pi : ℂ) ^ 2) * ε ^ 0 + (3840 * (Real.pi : ℂ) ^ 2 -
  11520 * (zeta3 : ℂ)) * ε ^ 1 + (-1024 * (Real.pi : ℂ) ^ 4 + 46080 * (zeta3 : ℂ)) * ε ^ 2 +
  (7680 * (Real.pi : ℂ) ^ 4 - 600 * (Real.pi : ℂ) ^ 2 - 2880 * r + 72000 * (zeta3 : ℂ) - 472185)
  * ε ^ 3 + (-20480 * (Real.pi : ℂ) ^ 4 - 53040 * (Real.pi : ℂ) ^ 2 + 21600 * r - 547200 * (zeta3
  : ℂ) + 1624950) * ε ^ 4 + (23040 * (Real.pi : ℂ) ^ 4 + 104760 * (Real.pi : ℂ) ^ 2 - 57600 * r +
  803520 * (zeta3 : ℂ) - 1933875) * ε ^ 5 + (-9216 * (Real.pi : ℂ) ^ 4 - 54000 * (Real.pi : ℂ) ^
  2 + 64800 * r - 362880 * (zeta3 : ℂ) + 776790) * ε ^ 6 + (-25920 * r) * ε ^ 7

/-- The coefficient of `ε ^ 2` in the table of `I15`. -/
def i15c : ℂ :=
  (8 * (Real.log 2 : ℂ) ^ (4 : ℕ) + 16 * (Real.pi : ℂ) ^ (2 : ℕ) * (Real.log 2 : ℂ) ^ (2 : ℕ)
    - 60 * (Real.pi : ℂ) ^ (2 : ℕ) * (Real.log 2 : ℂ) - 62 / 45 * (Real.pi : ℂ) ^ (4 : ℕ)
    + 192 * (Li 4 (1 / 2) : ℂ) + 210 * (zeta3 : ℂ) + 145 / 3 * (Real.pi : ℂ) ^ (2 : ℕ)
    - 14917 / 64)

/-- The numerator after the poles cancel. -/
def sigmaPoly (r s ε : ℂ) : ℂ := (23040 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 - 34560 * (zeta3 :
  ℂ)) * ε ^ 0 + (-264960 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 + 4096 * (Real.pi : ℂ) ^ 4 +
  139200 * (Real.pi : ℂ) ^ 2 - 2880 * s + 743040 * (zeta3 : ℂ) - 671265) * ε ^ 1 + (1152000 *
  (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 - 30720 * (Real.pi : ℂ) ^ 4 - 1044000 * (Real.pi : ℂ) ^ 2
  + 33120 * s + 11520 * r - 4320000 * (zeta3 : ℂ) + 6367950) * ε ^ 2 + (-2361600 * (Real.log 2 :
  ℂ) * (Real.pi : ℂ) ^ 2 + 81920 * (Real.pi : ℂ) ^ 4 + 2784000 * (Real.pi : ℂ) ^ 2 - 144000 * s -
  86400 * r + 10454400 * (zeta3 : ℂ) - 15270075) * ε ^ 3 + (2280960 * (Real.log 2 : ℂ) * (Real.pi
  : ℂ) ^ 2 - 92160 * (Real.pi : ℂ) ^ 4 - 3132000 * (Real.pi : ℂ) ^ 2 + 295200 * s + 230400 * r -
  11197440 * (zeta3 : ℂ) + 14569470) * ε ^ 4 + (-829440 * (Real.log 2 : ℂ) * (Real.pi : ℂ) ^ 2 +
  36864 * (Real.pi : ℂ) ^ 4 + 1252800 * (Real.pi : ℂ) ^ 2 - 285120 * s - 259200 * r + 4354560 *
  (zeta3 : ℂ) - 4944240) * ε ^ 5 + (103680 * s + 103680 * r) * ε ^ 6

theorem tendsto_omegaOf : Tendsto omegaOf (𝓝[≠] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
  obtain ⟨R, hR, h⟩ := hasTruncLaurent_setDMasterI16
  have h1 : ContinuousAt (fun ε => omegaPoly (R ε) ε / (23040 * ε - 5760)) 0 := by
    unfold omegaPoly
    have := hR.continuousAt
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h3 : omegaPoly (R 0) 0 / (23040 * 0 - 5760) = (Real.pi : ℂ) ^ 2 / 6 := by
    unfold omegaPoly
    ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [h, eventually_den] with ε e1 ⟨e2, e3, e4⟩
  have e5 : 23040 * ε - 5760 = -5760 * (1 - 4 * ε) := by ring
  have e6 : 1 - ε * 4 ≠ 0 := by rwa [mul_comm ε]
  rw [omegaOf, e1, setDLaurentI16, omegaPoly, e5]
  field_simp
  ring

theorem tendsto_sigmaOf : Tendsto sigmaOf (𝓝[≠] 0)
    (𝓝 (3 / 8 * (zeta3 : ℂ) - (Real.pi : ℂ) ^ 2 * (Real.log 2 : ℂ) / 4)) := by
  obtain ⟨R, hR, h⟩ := hasTruncLaurent_setDMasterI16
  obtain ⟨S, hS, h'⟩ := hasTruncLaurent_setDMasterI15
  have h1 : ContinuousAt (fun ε => sigmaPoly (R ε) (i15c + ε * S ε) ε /
      (368640 * ε - 92160)) 0 := by
    unfold sigmaPoly
    have := hR.continuousAt
    have := hS.continuousAt
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h3 : sigmaPoly (R 0) (i15c + 0 * S 0) 0 / (368640 * 0 - 92160) =
      3 / 8 * (zeta3 : ℂ) - (Real.pi : ℂ) ^ 2 * (Real.log 2 : ℂ) / 4 := by
    unfold sigmaPoly
    ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [h, h', eventually_den] with ε e1 e1' ⟨e2, e3, e4⟩
  have e5 : 368640 * ε - 92160 = -92160 * (1 - 4 * ε) := by ring
  have e6 : 1 - ε * 4 ≠ 0 := by rwa [mul_comm ε]
  rw [sigmaOf, betaOf, omegaOf, e1, e1', setDLaurentI16, setDLaurentI15, sigmaPoly, e5, i15c]
  field_simp
  ring

/-! ### The two integrals -/

/-- The integral `S₀`. -/
theorem value_s0 : ∀ᶠ d in toFour, ∀ t, 0 < t → twoLoop.value d t 1911 =
    (tadG d : ℂ) ^ 2 * (epsOf d * (epsOf d - 1) * setDMasterI16 (epsOf d)) := by
  filter_upwards [eventually_dims shell_I16, toFour_dims,
    tendsto_epsOf.eventually eventually_den] with d h1 h2 ⟨h3, h4, _⟩ t ht
  have hd := irr_of_dims h2
  have h5 := h1 t
  rw [value_I16 hd (by linarith [h2.1]) ht, value_one hd ht, gamma_epsOf] at h5
  have h6 : ((tadG d / ((2 - d / 2) * (1 - d / 2)) : ℝ) : ℂ) =
      tadG d / (epsOf d * (epsOf d - 1)) := by
    simp only [epsOf]
    push_cast
    congr 1
    ring
  have h7 : (tadG d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (tadG_pos h2).ne'
  rw [h6] at h5
  field_simp at h5 ⊢
  linear_combination h5

/-- The integral `S₃`. -/
theorem value_s3_eq : ∀ᶠ d in toFour, ∀ t, 0 < t → twoLoop.value d t 68719478664 =
    2 * (tadG d : ℂ) ^ 2 * betaOf (epsOf d) := by
  filter_upwards [eventually_dims shell_I15, toFour_dims,
    tendsto_epsOf.eventually eventually_den] with d h1 h2 ⟨h3, h4, _⟩ t ht
  have hd := irr_of_dims h2
  have h0 : 0 < d := by linarith [h2.1]
  have h5 := h1 t
  rw [gamma_epsOf] at h5
  have h6 : ((tadG d / ((2 - d / 2) * (1 - d / 2)) : ℝ) : ℂ) =
      tadG d / (epsOf d * (epsOf d - 1)) := by
    simp only [epsOf]
    push_cast
    congr 1
    ring
  have h7 : (tadG d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (tadG_pos h2).ne'
  have h8 := StartRed.B6.reduction hd h2.1 h2.2.1 ht
  rw [value_s3 hd h0 ht, value_one_three hd ht, h5, value_I18 hd h0 ht, value_u1 hd ht,
    value_one hd ht, h6] at h8
  have h9 : (d : ℂ) = 4 - 2 * epsOf d := by simp only [epsOf]; ring
  rw [betaOf]
  rw [h9] at h8
  generalize epsOf d = ε at *
  push_cast at h8
  have h10 : (tadG d : ℂ) * (twoLoop.value d t 68719478664 -
      2 * (tadG d : ℂ) ^ 2 * ((2 * (1 - 2 * ε) * (2 - 2 * ε) * (2 - 6 * ε) * (4 - 6 * ε) *
        setDMasterI15 ε + (6 - 22 * ε) * (2 - 2 * ε) ^ 3 / (ε * (ε - 1)) ^ 3) / 1024)) = 0 := by
    generalize ε * (ε - 1) = D at h8 ⊢
    linear_combination h8 / 512
  exact sub_eq_zero.1 ((mul_eq_zero.1 h10).resolve_left h7)

/-- Two independent electrons to the power 3. -/
theorem value_tt : ∀ᶠ d in toFour, ∀ t, 0 < t → twoLoop.value d t 137438953625 =
    (tadG d : ℂ) ^ 2 / 4 := by
  filter_upwards [toFour_dims] with d h2 t ht
  have hd := irr_of_dims h2
  rw [value_u3 hd ht, value_one_three hd ht]
  push_cast
  ring

end

end QED.FourLoop.SetThree.Num

end
