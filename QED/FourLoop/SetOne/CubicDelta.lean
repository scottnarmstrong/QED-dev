/-
Portions adapted for two insertions from QED/ChainProof/
SetCRegBndSCOutRadial.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicSCBound
public import QED.ChainProof.SetCRegBndSCOutMasters
public import QED.TwoLoop.UnitSCGraphCpMain
public import QED.ChainProof.SetCRegBndSCOutRadial
import all QED.ChainProof.SetCRegBndSCOutRadial
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The outer line minus the single pole
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainProof.SetCK
open QED.TwoLoop.UnitSCCorner QED.TwoLoop.UnitSCCornerMain
open QED.TwoLoop.UnitXClose (integral_triangle_eq_yxi)
open QED.TwoLoop.UnitXGraph (innerTriangle measurableSet_innerTriangle)
def scOutDelta (m T : ℝ) (p : ℝ × ℝ) (u : ℝ) : ℝ :=
  line3 1 (p.1 / m) (p.2 / m) T u - scOutPole T u
private theorem scOut_delta_meas (m T : ℝ) (p : ℝ × ℝ) : Measurable (scOutDelta m T p) := by
  have hm : Measurable (line3 1 (p.1 / m) (p.2 / m) T) :=
    (measurable_line3 1 (p.1 / m) (p.2 / m)).comp
    (measurable_const.prodMk measurable_id)
  unfold scOutDelta scOutPole
  fun_prop
theorem scOut_delta_deriv_eq {m T : ℝ} {p : ℝ × ℝ}
    (hm : 0 < m) (hT : 0 < T) (ha : 0 < p.1) (hb : 0 < p.2) {u : ℝ} (hu : 0 < u) :
    deriv (scOutDelta m T p) u =
      deriv (line3 1 (p.1 / m) (p.2 / m) T) u - (-1 / (u + T) ^ 2) := by
  have h := hasDerivAt_line3 one_pos (div_pos ha hm) (div_pos hb hm) hT hu
  exact ((h.congr_deriv h.deriv.symm).sub (scOut_pole_hasDeriv hT hu)).deriv
private theorem scOut_delta_bounds {m T : ℝ} {p : ℝ × ℝ}
    (hm : 0 < m) (hT : 0 < T) (hp : 0 < p.1 ∧ p.1 ≤ p.2) {u : ℝ} (hu : 0 < u) :
    |scOutDelta m T p u| ≤ 2 / (u + T) ∧
      u * |deriv (scOutDelta m T p) u| ≤ 4 / (u + T) := by
  have ha := div_pos hp.1 hm
  have hab := div_le_div_of_nonneg_right hp.2 hm.le
  have h := line3_le_single one_pos ha hab hT hu.le
  have hd := mul_abs_deriv_line3_le one_pos ha hab hT hu
  simp only [one_pow, mul_one] at h hd
  rw [scOut_delta_deriv_eq hm hT hp.1 (hp.1.trans_le hp.2) hu]
  have hsum := add_pos hu hT
  constructor
  · unfold scOutDelta scOutPole
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (line3_nonneg ha (ha.trans_le hab) hT one_pos hu.le),
      abs_of_nonneg (one_div_nonneg.mpr hsum.le)]
    linarith only [h, show 2 / (u + T) = 1 / (u + T) + 1 / (u + T) by ring]
  · have hb : u * |-1 / (u + T) ^ 2| ≤ 1 / (u + T) := by
      rw [abs_div, abs_neg, abs_one, abs_of_nonneg (sq_nonneg _), mul_one_div,
        div_le_div_iff₀ (sq_pos_of_pos hsum) hsum]
      nlinarith only [mul_nonneg hT.le hsum.le]
    exact (mul_le_mul_of_nonneg_left (abs_sub ..) hu.le).trans (by
      rw [mul_add]
      linarith only [hd, hb, show 4 / (u + T) = 3 / (u + T) + 1 / (u + T) by ring])
private theorem scOut_delta_finite {m T u : ℝ} (hm : 0 < m) (hT : 0 < T) (hu : 0 < u)
    {g : ℝ × ℝ → ℝ} (hg : Tendsto g scOutFilter (𝓝 u)) :
    Tendsto (fun p => scOutDelta m T p (g p)) scOutFilter (𝓝 0) ∧
      Tendsto (fun p => deriv (scOutDelta m T p) (g p)) scOutFilter (𝓝 0) := by
  have h := (tendsto_line3_regulators hm hT hu hg).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div (hg.add_const T) (add_pos hu hT).ne')
  have hd := (tendsto_deriv_line3_regulators hm hT hu hg).sub
    ((tendsto_const_nhds (x := (-1 : ℝ))).div ((hg.add_const T).pow 2)
      (pow_ne_zero _ (add_pos hu hT).ne'))
  rw [sub_self] at h hd
  refine ⟨h, hd.congr' ?_⟩
  filter_upwards [eventually_regRange one_pos 1, hg (Ioi_mem_nhds hu)] with p hp hgp
  exact (scOut_delta_deriv_eq hm hT hp.1 (one_pos.trans hp.2.2) hgp).symm
private theorem scOut_delta_escape {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : Tendsto g scOutFilter atTop) :
    Tendsto (fun p => scOutDelta m T p (g p)) scOutFilter (𝓝 0) ∧
      Tendsto (fun p => deriv (scOutDelta m T p) (g p)) scOutFilter (𝓝 0) := by
  have h := tendsto_atTop_add_const_right _ T hg
  have h₀ := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h
  have h₁ := (tendsto_const_div_sq (-1)).comp h
  obtain ⟨hp, hd⟩ := tendsto_line3_and_deriv_atTop hm hT hg
  have e := hp.sub h₀
  have ed := hd.sub h₁
  rw [sub_self] at e ed
  refine ⟨e, ed.congr' ?_⟩
  filter_upwards [eventually_regRange one_pos 1, hg (Ioi_mem_atTop (0 : ℝ))] with p hp hgp
  exact (scOut_delta_deriv_eq hm hT hp.1 (one_pos.trans hp.2.2) hgp).symm
private theorem scOut_delta_contDiff {m T : ℝ} {p : ℝ × ℝ}
    (hm : 0 < m) (hT : 0 < T) (ha : 0 < p.1) (hb : 0 < p.2) {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 1 (scOutDelta m T p) s ∧ ContDiffAt ℝ 1 (deriv (scOutDelta m T p)) s := by
  let a := p.1 / m
  let b := p.2 / m
  let R := line3 1 a b T
  have ha' : 0 < a := div_pos ha hm
  have hb' : 0 < b := div_pos hb hm
  let D := fun v : ℝ => R v *
    (3 * (a ^ 2 / (v + a ^ 2)) - 3 * (v / (v + b ^ 2)) - v / (v + T)) / v -
      (-1 / (v + T) ^ 2)
  have hR : ContDiffAt ℝ 1 R s := by
    unfold R line3
    fun_prop (disch := positivity)
  have hP : ContDiffAt ℝ 1 (scOutPole T) s := by
    unfold scOutPole
    fun_prop (disch := positivity)
  have hD : ContDiffAt ℝ 1 D s := by
    unfold D
    fun_prop (disch := positivity)
  have hEq : deriv (scOutDelta m T p) =ᶠ[nhds s] D := by
    filter_upwards [Ioi_mem_nhds hs] with v hv
    rw [scOut_delta_deriv_eq hm hT ha hb hv]
    simp only [D, R, a, b]
    congr 1
    simpa only [one_pow, mul_one] using (hasDerivAt_line3 one_pos ha' hb' hT hv).deriv
  exact ⟨hR.sub hP, hD.congr_of_eventuallyEq hEq⟩
private theorem scOut_Q_finite {m T u : ℝ} (hm : 0 < m) (hT : 0 < T)
    (Y x : ℝ) (hu : 0 < u) {g : ℝ × ℝ → ℝ} (hg : Tendsto g scOutFilter (𝓝 u)) :
    Tendsto (fun p => selfOuterPhotonSlice (scOutDelta m T p) Y x (g p)) scOutFilter (𝓝 0) := by
  obtain ⟨h, hd⟩ := scOut_delta_finite hm hT hu hg
  simpa only [selfOuterPhotonSlice, mul_zero, add_zero] using
    (h.const_mul (x ^ 2 * (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2)).add
      (hd.const_mul (x ^ 4 * (2 + (1 - x) * (1 - Y)) / (4 * (1 - x))))
private theorem scOut_Q_escape {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (Y x : ℝ) {g : ℝ × ℝ → ℝ} (hg : Tendsto g scOutFilter atTop) :
    Tendsto (fun p => selfOuterPhotonSlice (scOutDelta m T p) Y x (g p)) scOutFilter (𝓝 0) := by
  obtain ⟨h, hd⟩ := scOut_delta_escape hm hT hg
  simpa only [selfOuterPhotonSlice, mul_zero, add_zero] using
    (h.const_mul (x ^ 2 * (3 * Y + 2 * ((1 - x) * (1 - Y))) / 2)).add
      (hd.const_mul (x ^ 4 * (2 + (1 - x) * (1 - Y)) / (4 * (1 - x))))

end
end QED.ChainPilot.Cubic
end
