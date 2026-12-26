/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Subtraction and the reference limit for a fixed fermion regulator
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

/-- The zero-momentum subtraction in the original mass units. -/
def subQ (Φ : Lepton.Flavors F) (rep : F → F) (e a b s : ℝ) : ℂ :=
  qPair Φ rep e a b s - qPair Φ rep e a b 0

/-- The error before charge normalization. -/
def remainder (Φ : Lepton.Flavors F) (rep : F → F) (e a b s : ℝ) : ℂ :=
  subQ Φ rep e a b s - asmPolLim Φ rep e s

theorem diag (w : Config P Φ rep m) (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ => subQ Φ rep P.e t⁻¹ t s) atTop (𝓝 (asmPolLim Φ rep P.e s)) := by
  have hm := w.hm
  exact dec_tendsto_asmPolLim (Φ := Φ) (rep := rep) w.hm w.mass w.repr P w.he w.pv₁ w.pv₂
    (faceId_decFaceGen_all P.e) (by nlinarith)

theorem at_zero (w : Config P Φ rep m) (a b : ℝ) : remainder Φ rep P.e a b 0 = 0 := by
  have h := diag w le_rfl
  simp only [subQ,sub_self] at h
  have e := tendsto_nhds_unique h tendsto_const_nhds
  simp [remainder, subQ, e]

omit [DecidableEq F] in
theorem diff {e : ℝ} (x y : ℝ) :
    subQ Φ rep e a b x - subQ Φ rep e a b y =
      qPair Φ rep e a b x - qPair Φ rep e a b y := sub_sub_sub_cancel_right _ _ _
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
