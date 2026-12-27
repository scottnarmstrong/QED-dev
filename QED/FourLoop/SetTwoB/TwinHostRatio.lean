/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinHostAdjust
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Transport of the photon difference on the shifted and Euclidean contours
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Host
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Tube (turn strip)
variable {B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

open Axial
open QED.ChainProof.SetCRegDisp
open QED.ChainProof.SetCMainB
open scoped Real
variable {u : ℝ}

open scoped Classical
open Drive
variable {n r s L : ℕ} {C : Plate n r s} {A : Factor (s+1)}
variable {f g : ℂ → ℂ}

open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.Resolvent
variable {a b c : ℝ} {J : Single.Reader}

theorem ratio_mul (hp : Physical P) (b : ℝ) (ha : z+(P.mγ:ℂ)^2 ≠ 0)
    (hl : z+(P.Λ:ℂ)^2 ≠ 0) (hb : z+(b:ℂ)^2 ≠ 0) :
    ratio P b z * ((z+(P.mγ:ℂ)^2)⁻¹ - (z+(P.Λ:ℂ)^2)⁻¹) =
      (z+(P.mγ:ℂ)^2)⁻¹ - (z+(b:ℂ)^2)⁻¹ := by
  have hd : (P.Λ:ℂ)^2 - (P.mγ:ℂ)^2 ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (pow_lt_pow_left₀ hp.hL hp.hγ.le (by decide : 2 ≠ 0))).ne'
  rw [ratio,size]
  push_cast
  field_simp
  ring

theorem ratio_diff (hp : Physical P) (hb : floorMass P ≤ b^2) (x : E L) (j : Fin L) :
    ratio P b (sampled P j x) * diff P 0 (mainLine P L x j) =
      diff (high P b) 0 (mainLine P L x j) := by
  have h := safe_final hp.toRegulated le_rfl x j
  have h' := nz hp.toRegulated hb (sampled_mem hp.toRegulated j x)
  simp only [diff,denC,ofReal_zero,zero_mul,sub_zero,high,sampled,ofReal_pow] at h h' ⊢
  exact ratio_mul hp b h.1 h.2 h'

open QED.TwoLoop.UnitVPLink (photonD)

theorem ratio_real (hp : Physical P) (hb : floorMass P ≤ b^2)
    {x : ℝ} (hx : 0 ≤ x) :
    ratio P b x * (photonD P.mγ P.Λ x:ℂ) = (photonD P.mγ b x:ℂ) := by
  have h (d : ℝ) (hd : 0 < d) : (x:ℂ)+(d:ℂ)^2 ≠ 0 := by
    exact_mod_cast (add_pos_of_nonneg_of_pos hx (sq_pos_of_pos hd)).ne'
  have h' := nz hp.toRegulated hb (real_mem hp.toRegulated hx)
  rw [ofReal_pow] at h'
  simp only [photonD,one_div,ofReal_sub,ofReal_inv,ofReal_add,ofReal_pow]
  exact ratio_mul hp b (h _ hp.hγ) (h _ hp.hΛ) h'

theorem real_eq (hp : Physical P) (hb : floorMass P ≤ b^2) (T : ℝ) :
    Single.radial P (adjust P b T) = Single.radial (high P b) (signal (high P b) T) := by
  funext x
  let y := max x 0
  have he : adjust P b T y * (photonD P.mγ P.Λ y:ℂ)^2 =
      signal P T y * (photonD P.mγ b y:ℂ)^2 := by
    rw [adjust,← ratio_real hp hb (le_max_right x 0)]
    ring
  have hh := congrArg Complex.re he
  simp only [← ofReal_pow,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at hh
  change units P * (adjust P b T y).re * y * photonD P.mγ P.Λ y^2 =
    units P * (signal P T y).re * y * photonD P.mγ b y^2
  linear_combination units P * y * hh
end
end QED.ChainPilot.Twin.Ward.Host
end
