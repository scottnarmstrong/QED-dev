/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.AxisCompactTwo
public import QED.FourLoop.SetTwo.AxisCompactInterpolate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Power saving for spacelike increments at adjacent photon scales
-/

@[expose] public section

open Complex MeasureTheory Set QED.WickModel QED.Graded
open scoped Real
open QED.GradedProof.RPi4 QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
noncomputable section

variable {P : Params} {F : Type} [Fintype F] [DecidableEq F]
  {Φ : Lepton.Flavors F} {rep : F → F} {m S c s a b x y : ℝ}

/-- The IR shell costs `b^(1/4)`. In the UV first subtract the zero-momentum term,
then interpolate to get `(a⁻¹)^(1/2)`. Neither constant depends on the shell. -/
theorem shells (w : Config P Φ rep m) (hS : 0 < S) :
    ∃ L H : ℝ, 0 ≤ L ∧ 0 ≤ H ∧
      (∀ a b, 0 < a → a ≤ b → b ≤ 2*a → b ≤ 1 →
       ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
        ‖qPair Φ rep P.e a b x - qPair Φ rep P.e a b y‖ ≤ L*b^(1/4 : ℝ)*|x-y|) ∧
      (∀ a b, 1 ≤ a → a ≤ b → b ≤ 2*a →
       ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
        ‖qPair Φ rep P.e a b x - qPair Φ rep P.e a b y‖ ≤ H*(a⁻¹)^(1/2 : ℝ)*|x-y|) := by
  have hm := w.hm
  let δ := m^2/2
  have hd : 0 < δ := by positivity
  have hd' : 2*δ = m^2 := by dsimp [δ]; ring
  set T := S + 2*δ
  have hT : 0 < T := by positivity
  let c := 1 + T
  have hc : 0 < c := by positivity
  have hTc : T < 2*c^2 := by dsimp [c]; nlinarith
  have h0 : -(4*m^2) < -(2*δ) := by nlinarith
  obtain ⟨A,hA,hlight⟩ := exists_norm_qPair_comparable_le P Φ rep w.hm w.mass w.repr
    w.pv₁ w.pv₂ w.he h0 (by linarith : -(2*δ) ≤ T)
  obtain ⟨D,hheavy⟩ := exists_norm_qPair_sub_heavy_le Φ rep P w.hm w.mass w.repr w.pv₁ w.pv₂
    w.he hc h0 (by linarith) hT.le hTc fun z hz hzT =>
      faceId_decFaceGen_all P.e F Φ rep m w.hm w.mass w.repr w.pv₁ w.pv₂ c z hc
        (h0.trans_le hz) (hzT.trans_lt hTc)
  obtain ⟨B,hB,h2⟩ := curvature w hT
  rw [← hd'] at h2
  refine ⟨4*A/δ + B*δ, 4*|D|/δ + B*δ, by positivity, by positivity, ?_, ?_⟩
  · intro a b ha hab hb2 hb1 x hx y hy
    have hb := ha.trans_le hab
    have hs : (b^(1/4 : ℝ))^2 = Real.sqrt b := by
      rw [Real.sqrt_eq_rpow, sq, ← Real.rpow_add hb]
      norm_num
    refine window (f := qPair Φ rep P.e a b) hd hA hB
      (Real.rpow_pos_of_pos hb (1/4))
      (Real.rpow_le_one hb.le hb1 (by norm_num)) ?_ (h2 a b ha hab hb2) hx hy
    intro z hz
    rw [hs]
    exact hlight a b z ha hab hb2 hb1 hz.1 hz.2
  · intro a b ha hab hb2 x hx y hy
    have ha0 := one_pos.trans_le ha
    have hs : ((a⁻¹)^(1/2 : ℝ))^2 = a⁻¹ := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    let f := fun z => qPair Φ rep P.e a b z - qPair Φ rep P.e a b 0
    have hc2 : ∀ z h, z ∈ Icc (-(2*δ)) T → z + 2*h ∈ Icc (-(2*δ)) T →
        ‖f (z + 2*h) - 2*f (z+h) + f z‖ ≤ B*h^2 := by
      intro z h hz hz'
      refine le_trans (le_of_eq ?_) (h2 a b ha0 hab hb2 z h hz hz')
      unfold f
      congr 1
      ring
    rw [← sub_sub_sub_cancel_right (qPair Φ rep P.e a b x) (qPair Φ rep P.e a b y)
      (qPair Φ rep P.e a b 0)]
    refine window (f := f) hd (abs_nonneg D) hB
      (Real.rpow_pos_of_pos (inv_pos.mpr ha0) (1/2))
      (Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ ha) (by norm_num)) ?_ hc2 hx hy
    intro z hz
    rw [hs, ← div_eq_mul_inv]
    exact (hheavy z hz.1 hz.2 a b ha hab).trans
      (div_le_div_of_nonneg_right (le_abs_self D) ha0.le)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray.Axis
end
