/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Take the Pauli quotient along the physical rest curve
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}
open QED.ChainProof.HCBB2 QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalfAtAssembly
open QED.OneLoop.VertexLimit
open QED.Integration (feynmanMeasure)
open scoped Real
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open QED.ChainPilot.Cubic (charge)

def quot (m v : ℝ) := shape m (curveQ m v) / (v:ℂ)^2

theorem shape_limit (m : ℝ) :
    Tendsto (quot m) (𝓝[≠] 0) (𝓝 (64 * (m:ℂ)^6)) := by
  have hq := (tendsto_curveQ_nhdsGE m).mono_right nhdsWithin_le_nhds
  have h₁ := (Complex.continuous_ofReal.tendsto _).comp (tendsto_curveQ_div m)
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp hq
  have h := h₁.mul (((tendsto_const_nhds (x := 4 * (m:ℂ)^2)).add h₂).pow 2)
  convert h using 1
  · funext v
    simp only [quot,shape,Function.comp_apply,ofReal_div,ofReal_pow]
    ring
  · congr 1
    push_cast
    ring

def G₀ (P : Params) (T : ℝ) :=
  gainG P * (64 * (P.m:ℂ)^6) * (atG P T 0 : ℂ)
def M₀ (P : Params) (T : ℝ) (d : Fin 2) :=
  gainM P * (64 * (P.m:ℂ)^6) * (atM P T d 0 : ℂ)

theorem g_curve (hp : Regulated P) (T : ℝ) :
    Tendsto (fun v => GV P T (curveMomentum P.m v) (restMomentum P.m) / (v:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (G₀ P T)) := by
  have h : Tendsto (atG P T) (𝓝[≥] 0) (𝓝 (atG P T 0)) :=
    (tendsto_integral_kernVP_zero hp.hγ hp.hΛ hp.hm).const_mul _
  refine (((shape_limit P.m).const_mul (gainG P)).mul
    (Complex.continuous_ofReal.tendsto _ |>.comp (h.comp (tendsto_curveQ_nhdsGE P.m)))).congr' ?_
  filter_upwards [along hp] with v hv
  simp only [valueG,dot_curveMomentum_sub _ hv.1,Function.comp_apply,quot]
  ring

theorem m_curve (hp : Regulated P) (ht : Photon.admits P T) (d : Fin 2) :
    Tendsto (fun v => MV P T (curveMomentum P.m v) (restMomentum P.m) d / (v:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (M₀ P T d)) := by
  have h : Tendsto (atM P T d) (𝓝[≥] 0) (𝓝 (atM P T d 0)) :=
    tendsto_combW_zero hp.hm (low_pos hp ht) (low_le P T) d
  refine (((shape_limit P.m).const_mul (gainM P)).mul
    (Complex.continuous_ofReal.tendsto _ |>.comp (h.comp (tendsto_curveQ_nhdsGE P.m)))).congr' ?_
  filter_upwards [along hp] with v hv
  simp only [valueM,dot_curveMomentum_sub _ hv.1,Function.comp_apply,quot]
  ring

theorem current_limit (hp : Regulated P) (ht : Photon.admits P T) (D : Ct) (i : Fin 3) :
    PiecePauli P.m (Unity.read (current i) P D T) (base P * d₁ P D * G₀ P T) := by
  apply tendsto_evenQuot_of_div
  refine ((g_curve hp T).const_mul _).congr' ?_
  filter_upwards [along hp] with v hv
  rw [current_value hp ht hv.2.1 hv.2.2, mul_div_assoc]

theorem kinetic_limit (hp : Regulated P) (ht : Photon.admits P T) (D : Ct) (i : Fin 2) :
    PiecePauli P.m (Unity.read (kinetic i) P D T)
      (base P * (w P D * G₀ P T + b P D * M₀ P T i.rev)) := by
  apply tendsto_evenQuot_of_div
  refine ((((g_curve hp T).const_mul (w P D)).add
    ((m_curve hp ht i.rev).const_mul (b P D))).const_mul _).congr' ?_
  filter_upwards [along hp] with v hv
  rw [kinetic_value hp ht hv.2.1 hv.2.2]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
