/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalOrigin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Scale the spectral mass to the electron mass without partial fractions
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

def jump (P : Params) := (P.Λ^2-P.mγ^2)^2

theorem jump_scale (P : Params) : (Photon.large P - Photon.small P)^2 = jump P / P.m^4 := by
  rw [Photon.large,Photon.small,div_pow,div_pow,← sub_div,div_pow,jump]
  ring

theorem ratio_sq (hp : Regulated P) (ht : Photon.admits P T) :
    (Drive.mass P T / P.m)^2 = T := by
  rw [div_pow,Drive.mass_sq hp ht]
  have hm := hp.hm.ne'
  field_simp

theorem homogeneity (hm : 0 < m) (p q t : ℝ) (z : ℝ × ℝ) :
    kernVP 1 (p/m) (q/m) (t/m) 0 z = m^4 * kernVP m p q t 0 z := by
  have h (u : ℝ) : kDen 1 (u/m) 0 z = kDen m u 0 z / m^2 := by
    unfold kDen kC
    field_simp
    ring
  simp only [kernVP,kern5,h,div_mul_div_comm,div_div_eq_mul_div,kC]
  rw [← mul_div_assoc]
  ring

theorem scaled_G (hp : Regulated P) (ht : Photon.admits P T) :
    jump P * (∫ z, kernVP P.m P.mγ P.Λ (Drive.mass P T) 0 z ∂feynmanMeasure) =
      2 * charge (P.mγ/P.m) (P.Λ/P.m) T := by
  have h := integral_kernVP_one_zero_mul (P.mγ/P.m) (P.Λ/P.m) (Drive.mass P T/P.m)
  rw [ratio_sq hp ht] at h
  refine Eq.trans ?_ h
  simp_rw [homogeneity hp.hm,integral_const_mul]
  change _ = (Photon.large P - Photon.small P)^2 * _
  rw [jump_scale,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 4 hp.hm.ne')]

theorem scaled_poles (hp : Regulated P) (ht : Photon.admits P T) :
    msW (Photon.small P) (Photon.large P) T = fun i => poles P T i / P.m := by
  have h : Real.sqrt T = Drive.mass P T / P.m := by
    nth_rw 1 [← ratio_sq hp ht]
    exact Real.sqrt_sq (div_pos (Drive.mass_pos hp ht) hp.hm).le
  funext i
  simp only [msW,Photon.small,Photon.large,Real.sqrt_sq (div_pos hp.hγ hp.hm).le,
    Real.sqrt_sq (div_pos hp.hΛ hp.hm).le,h]
  fin_cases i <;> rfl

theorem scaled_M (hp : Regulated P) (ht : Photon.admits P T) (d : Fin 2) :
    jump P * atM P T d 0 =
      6 * vpInsertW T (Photon.small P) (Photon.large P) / P.m^2 := by
  have ha : 0 < Photon.small P := pow_pos (div_pos hp.hγ hp.hm) 2
  have hb : 0 < Photon.large P := pow_pos (div_pos hp.hΛ hp.hm) 2
  have h : vpInsertW T (Photon.small P) (Photon.large P) =
      (Photon.large P-Photon.small P)^2 / 6 * combW 1 0 (msW (Photon.small P) (Photon.large P) T) d :=
    vpInsertW_eq_comb ha hb (ht.pos hp) d
  rw [atM,combW_zero_scale hp.hm,h,jump_scale,scaled_poles hp ht]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
