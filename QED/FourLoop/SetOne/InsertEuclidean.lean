/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerLambda
public import QED.FourLoop.SetOne.InsertCut
public import QED.FourLoop.Statement.KsRegLimit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The spacelike insertion with the regulated polarization and marked photon
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.Corner
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS
namespace QED.ChainPilot.Insert
noncomputable section

open QED.WickModel (Params)
open QED.Graded QED.Chain.ChainB QED.ChainProof.SetANestedAt
open QED.ChainProof.SetARegLim QED.TwoLoop.UnitVPLink QED.OrderNine KS

theorem growth {q : ℝ} (hq : 0 ≤ q) :
    (1+log (1+q))^2 ≤ 16*(1+√q) := by
  have h1 : 0 < 1+q := by linarith
  have h2 := Real.sqrt_pos.mpr h1
  have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h2)
  rw [Real.log_sqrt h2.le,Real.log_sqrt h1.le] at h3
  have h4 := Real.log_nonneg (le_add_of_nonneg_right hq)
  have h5 : √(1+q) ≤ 1+√q := by
    nlinarith only [Real.sq_sqrt h1.le,Real.sq_sqrt hq,Real.sqrt_nonneg q,h2]
  calc
    _ ≤ (4*√√(1+q))^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith only [h3]) _
    _ = 16*√(1+q) := by rw [mul_pow,Real.sq_sqrt h2.le];ring
    _ ≤ _ := by linarith

def probe (P X : Params) (x : ℝ) :=
  setCLambda x * (16*π^4 / P.e^4 *
    (kY P.m x * setAR P X.mγ X.Λ X.M₁ X.M₂ (kY P.m x)))

def guardFun (C x : ℝ) :=
  (|setCLambda x| + lambdaRoot x) * (16*π^4 * |C| * 16)

variable {P X : Params} {x C : ℝ}

theorem guard_int (C : ℝ) : Integrable (guardFun C) μ :=
  (lambda_int.abs.add vertex_size.1).mul_const _

theorem probe_meas (h : Valid P X) : Measurable (probe P X) := by
  obtain ⟨ha,_,_⟩ := setAPhotonReg h.hm _ _ _ _ h.h₁ h.h₂ h.hg h.hL
  have hk : Measurable (kY P.m) := measurable_const.mul measurable_photonVar
  exact lambda_meas.mul (measurable_const.mul (hk.mul (ha.comp hk)))

theorem probe_eq (h : Valid P X) (hx : x ∈ J) :
    probe P X x = setCLambda x * (16*π^4 * (pol P X (kY P.m x)).re) *
      (kY P.m x * photonD X.mγ X.Λ (kY P.m x))^2 := by
  have hk := kY_pos h.hm hx
  unfold probe pol setAR
  simp only [hk, ↓reduceIte]
  rw [← Complex.ofReal_pow,Complex.div_ofReal_re]
  ring

theorem probe_le {n} (h : Test P C n X) (hx : x ∈ J) :
    ‖probe P X x‖ ≤ guardFun C x := by
  have hk := kY_pos h.hm hx
  have hb := h.bound _ hk.le
  rw [kY_div h.hm] at hb
  obtain ⟨hd,hD⟩ := photonD_bounds h.hg h.hL.le hk.le
  have hd' : (kY P.m x * photonD X.mγ X.Λ (kY P.m x))^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hd hD 2
  have hv := (Complex.abs_re_le_norm _).trans hb
  have hg : |(pol P X (kY P.m x)).re| ≤ |C| * (16*(1+√(setCKQ x))) :=
    hv.trans (mul_le_mul (le_abs_self C) (growth (Same.qnn hx)) (sq_nonneg _) (abs_nonneg _))
  rw [probe_eq h.toValid hx,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 16*π^4),abs_of_nonneg (sq_nonneg (kY P.m x * photonD X.mγ X.Λ (kY P.m x)))]
  refine (mul_le_of_le_one_right (by positivity) hd').trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity))
    (abs_nonneg _)).trans_eq ?_
  rw [guardFun,lambdaRoot]
  ring
def readout (P X : Params) := ∫ x, probe P X x ∂μ

theorem probe_lim {Y : ℕ → Params} (h : ∀ n, Test P C n (Y n)) (hx : x ∈ J) :
    Tendsto (fun n => probe P (Y n) x) atTop (𝓝 (QFT.Corner.euclidean x)) := by
  have hm := (h 0).hm
  have hk := kY_pos hm hx
  have hl := (Complex.continuous_re.tendsto _).comp (Test.pol_lim h hk.le)
  have hv := (((hl.const_mul (16*π^4)).const_mul (setCLambda x))).mul
    ((Test.photon_lim h hk).pow 2)
  have he : setCLambda x * (16*π^4 * (goal P (kY P.m x)).re) * (1:ℝ)^2 =
      QFT.Corner.euclidean x := by
    rw [goal,kY_div hm,Complex.ofReal_re,mul_div_cancel₀ _ (show (16:ℝ)*π^4 ≠ 0 by positivity),
      one_pow,mul_one]
    rfl
  rw [he] at hv
  exact hv.congr fun n => (probe_eq (h n).toValid hx).symm

theorem readout_lim {Y : ℕ → Params} (h : ∀ n, Test P C n (Y n)) :
    Tendsto (fun n => readout P (Y n)) atTop (𝓝 result) := by
  rw [← representation.1.2]
  apply tendsto_integral_of_dominated_convergence (guardFun C)
  · exact fun n => (probe_meas (h n).toValid).aestronglyMeasurable
  · exact guard_int C
  · exact fun n => inside.mono fun _ hx => probe_le (h n) hx
  · exact inside.mono fun _ hx => probe_lim h hx

theorem euclidean_cutoffs (he : P.e ≠ 0) (hm : 0 < P.m) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun Y => Integrable (probe P Y) μ ∧ |readout P Y - result| < η := by
  obtain ⟨C,hC⟩ := tests he hm
  refine Cutoffs.diagonal hC fun Y h => ?_
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (readout_lim h) _ hη).exists
  rw [Real.dist_eq] at hn
  exact ⟨n,(guard_int C).mono' (probe_meas (h n).toValid).aestronglyMeasurable
    (inside.mono fun _ hx => probe_le (h n) hx),hn⟩

end
end QED.ChainPilot.Insert
end
