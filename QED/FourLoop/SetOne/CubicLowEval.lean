/-
Adapted for positive auxiliary masses from
QED/ChainProof/SetCRegKKGe.lean,
QED/ChainProof/SetCRegKKVal.lean,
QED/ChainProof/SetCRegKKScl.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.ChainProof.SetCRegKKGe
public import QED.ChainProof.SetCRegKKVal
public import QED.ChainProof.SetCRegKKScl
public import QED.FourLoop.SetOne.CubicLowFive

/-!
# Normalization of the longitudinal sum for every positive mass
-/

@[expose] public section
namespace QED.ChainPilot.Cubic.Long
open QED.ChainProof
open Complex Real
open QED.WickModel (Params)

open QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitLLink (oneLoopF2)

/-- **The cancellation of the longitudinal parts for positive mass**: the longitudinal kernels of
the twelve main classes cancel the longitudinal share part at every regulator and every spectral
mass `T > 0`. -/
def Cancellation (P₀ : Params) : Prop :=
  ∀ mγ Λ T : ℝ, 0 < mγ → mγ < Λ → 0 < T →
    64 * π ^ 6 / P₀.e ^ 6 * ((1 / I) * ∑ i, uBDK P₀ i mγ Λ T).re =
      -(photonTail (vpPhotonT P₀.m mγ Λ T) 0 / 4 * (oneLoopF2 P₀.m mγ - oneLoopF2 P₀.m Λ))

/-- **The value of the sum of the longitudinal Pauli limits for positive mass**:
`Re kkSumP = -4 e⁵ m⁵/(π⁴ (Λ² - m_γ²)²) · ∫₀^∞ R_T · ΔF₂` for `T > 0`. -/
def SumFormula (P₀ : Params) : Prop :=
  ∀ mγ Λ T : ℝ, 0 < mγ → mγ < Λ → 0 < T →
    (kkSumP P₀ mγ Λ T).re = -(4 * P₀.e ^ 5 * P₀.m ^ 5 / (π ^ 4 * (Λ ^ 2 - mγ ^ 2) ^ 2) *
      photonTail (vpPhotonT P₀.m mγ Λ T) 0 * (oneLoopF2 P₀.m mγ - oneLoopF2 P₀.m Λ))

/-- **The cancellation for positive mass is the value of the sum of the twelve longitudinal Pauli
limits.** -/
theorem cancellation_iff (P₀ : Params) (he : P₀.e ≠ 0) (hm : P₀.m ≠ 0) :
    Cancellation P₀ ↔ SumFormula P₀ := by
  have key : ∀ mγ Λ : ℝ, 0 < mγ → mγ < Λ → ∀ T : ℝ,
      (64 * π ^ 6 / P₀.e ^ 6 * ((1 / I) * ∑ i, uBDK P₀ i mγ Λ T).re =
        -(photonTail (vpPhotonT P₀.m mγ Λ T) 0 / 4 *
          (oneLoopF2 P₀.m mγ - oneLoopF2 P₀.m Λ))) ↔
      ((kkSumP P₀ mγ Λ T).re = -(4 * P₀.e ^ 5 * P₀.m ^ 5 / (π ^ 4 * (Λ ^ 2 - mγ ^ 2) ^ 2) *
        photonTail (vpPhotonT P₀.m mγ Λ T) 0 * (oneLoopF2 P₀.m mγ - oneLoopF2 P₀.m Λ))) := by
    intro mγ Λ hmγ hΛ T
    have hd : Λ ^ 2 - mγ ^ 2 ≠ 0 := by nlinarith
    have hc : π ^ 4 * (Λ ^ 2 - mγ ^ 2) ^ 2 / (16 * P₀.e ^ 5 * P₀.m ^ 5) ≠ 0 := by positivity
    rw [kkCancel_lhs_eq P₀ he hm]
    constructor
    · intro h
      apply mul_left_cancel₀ hc
      rw [h]
      field_simp
      ring
    · intro h
      rw [h]
      field_simp
      ring
  exact ⟨fun h mγ Λ T h0 h1 hT => (key mγ Λ h0 h1 T).1 (h mγ Λ T h0 h1 hT),
    fun h mγ Λ T h0 h1 hT => (key mγ Λ h0 h1 T).2 (h mγ Λ T h0 h1 hT)⟩

/-- **Under the cancellation for positive mass the total kernel is the Feynman kernel** at every
spectral mass `T > 0`: transverse main kernels `uBDT`, the fixed counterterm kernels and the
Feynman shares `uSF`. -/
theorem setCKerRe_eq_feyn {P₀ : Params} (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hK : Cancellation P₀) {mγ Λ : ℝ} (hmγ : 0 < mγ) (hΛ : mγ < Λ) {T : ℝ} (hT : 0 < T) :
    setCKerRe P₀ (uBD P₀) mγ Λ T = kerRe P₀ (uBDT P₀) (uCBC P₀) (uSF P₀) mγ Λ T := by
  rw [setCKerRe_eq_add_long P₀ he hm _ hmγ (hmγ.trans hΛ) T, ← neg_neg (photonTail _ 0 / 4 * _),
    ← hK mγ Λ T hmγ hΛ hT]
  simp only [kerRe, uBD, Finset.sum_add_distrib]
  rw [show ∀ a b c d : ℂ, a + b + c + d = (a + c + d) + b from fun _ _ _ _ => by ring,
    mul_add, Complex.add_re]
  ring



open Complex Filter Topology Set
open QED.WickModel (Params)

open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB QED.ChainProof.SetCMain
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.LimitCovariance
open QED.TwoLoop.Relabel (CtClass)
open QED.TwoLoop.UnitLLink (oneLoopF2)

/-- **The sum of the twelve longitudinal Pauli limits from the scalar limit `L`**:
`kkSumP = kCst · (2π)⁴/(Λ² - m_γ²) · L · d1Zero` (charge `1`, `δ₁ = 1`). -/
theorem kkSumP_eqPos (P₀ : Params) (hm : 0 < P₀.m) {mγ Λ T : ℝ} (hmγ : 0 < mγ) (hΛ : mγ < Λ)
    (hT : 0 < T) {L : ℂ} (hL : Tendsto (fun ε => QED.OneLoop.energyFirstIntegral
      (kkScl mγ Λ (√(P₀.m ^ 2 * T) / 2) ε)) (𝓝[>] 0) (𝓝 L)) :
    kkSumP P₀ mγ Λ T = kCst { P₀ with mγ := mγ, Λ := Λ } *
      (kkVtxC { P₀ with mγ := mγ, Λ := Λ } * L *
        QED.TwoLoop.PauliZeroExplicit.d1Zero (kkD1Params { P₀ with mγ := mγ, Λ := Λ })) := by
  set R : Params := { P₀ with mγ := mγ, Λ := Λ }
  have hd := QED.TwoLoop.PauliZeroExplicit.tendsto_d1_explicit (c := .d1At1) (Or.inl rfl)
    (kkD1Params R) hm hmγ (hmγ.trans hΛ)
  simp only [kkD1Params_m] at hd
  refine tendsto_nhds_unique (tendsto_kkQ_fivePos P₀ hm hmγ hΛ hT)
    (((hd.const_mul (kkVtxC R * L)).const_mul (kCst R)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with u (hu0 : u ≠ 0) hu
  simp only [evenQuot]
  rw [kkQ5_eq_pauliNum (R := R) hm hmγ hΛ hL hu,
    kkQ5_eq_pauliNum (R := R) hm hmγ hΛ hL (neg_mem_Ioo_one' hu)]
  ring

/-- **The value of the scalar tadpole** at the spectral masses for positive mass: the
energy-first integral of `kkScl` at `t = √(m² T)/2` tends to `4 i π² ∫₀^∞ R_T / (Λ² - m_γ²)²`. -/
def Tadpole (m : ℝ) : Prop :=
  ∀ mγ Λ T : ℝ, 0 < mγ → mγ < Λ → 0 < T →
    Tendsto (fun ε => QED.OneLoop.energyFirstIntegral (kkScl mγ Λ (√(m ^ 2 * T) / 2) ε))
      (𝓝[>] 0) (𝓝 (((4 * Real.pi ^ 2 * photonTail (vpPhotonT m mγ Λ T) 0 /
        (Λ ^ 2 - mγ ^ 2) ^ 2 : ℝ) : ℂ) * I))

/-- **The cancellation for positive mass in its Pauli-limit form, from the scalar tadpole.** -/
theorem of_tadpole (P₀ : Params) (hm : 0 < P₀.m) (hS : Tadpole P₀.m) :
    SumFormula P₀ := by
  intro mγ Λ T hmγ hΛ hT
  rw [kkSumP_eqPos P₀ hm hmγ hΛ hT (hS mγ Λ T hmγ hΛ hT)]
  have hB := QED.TwoLoop.UnitLLink.oneLoopPauliZero_eq
    (kkD1Params { P₀ with mγ := mγ, Λ := Λ }) hm hmγ (hmγ.trans hΛ)
  simp only [kkD1Params] at hB
  have hd : (Λ ^ 2 - mγ ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm' : P₀.m ≠ 0 := hm.ne'
  simp only [kCst, kkVtxC, QED.TwoLoop.PauliZeroExplicit.d1Zero, kkD1Params, hB]
  set A := photonTail (vpPhotonT P₀.m mγ Λ T) 0
  set F := oneLoopF2 P₀.m mγ - oneLoopF2 P₀.m Λ
  have key : (QED.TwoLoop.ClassLimit.twoLoopNorm * ((I * (P₀.e : ℂ)) ^ 5 * (1 / I) ^ 4) *
      ((1 / I) * ((Λ ^ 2 - mγ ^ 2 : ℝ) : ℂ))) *
      ((((2 * Real.pi) ^ 4 / (Λ ^ 2 - mγ ^ 2) : ℝ) : ℂ) *
        (((4 * Real.pi ^ 2 * A / (Λ ^ 2 - mγ ^ 2) ^ 2 : ℝ) : ℂ) * I) *
        (((1 : ℝ) : ℂ) * I * (((1 : ℝ) : ℂ) * (4 * (P₀.m : ℂ) ^ 2) ^ 3 *
          (((1 : ℝ) ^ 2 / (8 * Real.pi ^ 2) * (2 * F) : ℝ) : ℂ) / (P₀.m : ℂ)))) =
      ((-(4 * P₀.e ^ 5 * P₀.m ^ 5 / (Real.pi ^ 4 * (Λ ^ 2 - mγ ^ 2) ^ 2) * A * F) : ℝ) : ℂ) := by
    simp only [QED.TwoLoop.ClassLimit.twoLoopNorm]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [key, Complex.ofReal_re]

/-- **The cancellation of the longitudinal parts for positive mass, from the scalar tadpole.** -/
theorem cancel_of_tadpole (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m)
    (hS : Tadpole P₀.m) : Cancellation P₀ :=
  (cancellation_iff P₀ he hm.ne').2 (of_tadpole P₀ hm hS)


open Complex MeasureTheory Set Filter Topology
open scoped Real
open QED.WickModel (Params)

open QED.ChainProof.SetCRegDisp
open QED.Integration QED.Integration.Feynman
open QED.Integration.TwoLoop (simplexPoint_castSucc simplexPoint_last)
/-- **The scalar Källén–Lehmann limit** for every positive mass. -/
theorem tadpole {m : ℝ} (hm : 0 < m) : Tadpole m := by
  intro mγ Λ T hmγ hlt hT
  have hΛ : 0 < Λ := hmγ.trans hlt
  have hT0 : 0 < T := by linarith
  have hmT : 0 ≤ m ^ 2 * T := by positivity
  have hτ : 0 < √(m ^ 2 * T) / 2 := by
    have : 0 < √(m ^ 2 * T) := Real.sqrt_pos.2 (by positivity)
    positivity
  have h4 : 4 * (√(m ^ 2 * T) / 2) ^ 2 = T * m ^ 2 := by
    rw [div_pow, Real.sq_sqrt hmT]
    ring
  have h := tendsto_energyFirstIntegral_kkScl hτ hmγ hΛ
  rw [h4] at h
  convert h using 4
  have hab : Λ ^ 2 - mγ ^ 2 ≠ 0 := by
    have : mγ ^ 2 < Λ ^ 2 := by gcongr
    linarith
  rw [photonTail_vpPhotonT hm hmγ hΛ hT0, integral_Ioi_kkProd (by positivity) (by positivity)
    (by positivity)]
  field_simp
  ring

/-- **The Källén–Lehmann sum for positive mass** for every positive electron mass. -/
theorem sum_formula (P₀ : Params) (hm : 0 < P₀.m) : SumFormula P₀ :=
  of_tadpole P₀ hm (tadpole hm)

/-- **The cancellation for positive mass** for every positive electron mass and nonzero
charge. -/
theorem cancel (P₀ : Params) (he : P₀.e ≠ 0) (hm : 0 < P₀.m) : Cancellation P₀ :=
  cancel_of_tadpole P₀ he hm (tadpole hm)

end QED.ChainPilot.Cubic.Long
end
