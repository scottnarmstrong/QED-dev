/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.OneMarkCarrier
public import QED.FourLoop.SetTwo.UniformSlope
public import QED.FourLoop.SetTwo.UniformExchange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Linear growth on the complex half-plane is enough to test a marked host
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}

open QED.ChainPilot.Dispersion.Continuation (link Matches Expansion)
open Tube.Second (threshold)
variable {f : ℂ → ℂ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Dispersion.Continuation (inside region)
open Tube.Second (threshold_pos)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform (Cover)
variable {T : ℝ} {L : ℕ} {C : Plate n r s}
variable {B : ℝ}

def zone (P : Params) := region (Tube.Second.threshold P)

structure Test (P : Params) (B : ℝ) (f : ℂ → ℂ) : Prop where
  positive : 0 ≤ B
  cont : ContinuousOn f (zone P)
  bound : ∀ z ∈ zone P, ‖f z‖ ≤ B * (1+‖z‖)

def Acts (P : Params) (f : ℂ → ℂ) := ∃ B, Test P B f

theorem of_expansion (hp : Regulated P) (h : Expansion (Tube.Second.threshold P) 1 f) :
    Acts P f := by
  obtain ⟨B,hB,hb⟩ := h.growth (Tube.Second.threshold_pos hp)
  exact ⟨B,hB,(h.holomorphic (Tube.Second.threshold_pos hp)).continuousOn,
    fun z hz => by simpa only [pow_one] using hb z hz⟩

theorem away (_hp : Regulated P) (hz : z ∈ zone P) :
    Tube.Second.threshold P ^ 2 ≤ ‖bridge P z‖ := by
  have h : -(Tube.Second.threshold P^2) < QFT.Fold.Extension.height z := hz
  have hc (a : ℂ) : QFT.Fold.Extension.height a ≤ 3*‖a‖ := by
    unfold QFT.Fold.Extension.height
    linarith [Complex.re_le_norm a,neg_le_abs a.im,abs_im_le_norm a]
  have he : QFT.Fold.Extension.height (bridge P z) =
      4*Tube.Second.threshold P^2 + QFT.Fold.Extension.height z := by
    simp only [bridge,QFT.Fold.Extension.height,add_re,add_im,ofReal_re,ofReal_im]
    ring
  linarith [hc (bridge P z)]

theorem away_ne (hp : Regulated P) (hz : z ∈ zone P) : bridge P z ≠ 0 :=
  norm_pos_iff.mp ((sq_pos_of_pos (Tube.Second.threshold_pos hp)).trans_le (away hp hz))

def cost (P : Params) (B : ℝ) := B * (5+(Tube.Second.threshold P^2)⁻¹) / ‖Photon.alpha P‖

theorem absorb (hp : Regulated P) (hz : z ∈ zone P) :
    1+‖z‖ ≤ (5+(Tube.Second.threshold P^2)⁻¹)*‖bridge P z‖ := by
  have h := away hp hz
  have he : ‖z‖ ≤ 5*‖bridge P z‖ := by
    have h0 := norm_sub_le (bridge P z) ((4*Tube.Second.threshold P^2:ℝ):ℂ)
    rw [show bridge P z - ((4*Tube.Second.threshold P^2:ℝ):ℂ) = z by unfold bridge; ring,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h0
    linarith
  have ht := sq_pos_of_pos (Tube.Second.threshold_pos hp)
  have ho : 1 ≤ (Tube.Second.threshold P^2)⁻¹ * ‖bridge P z‖ := by
    rw [← div_eq_inv_mul,le_div_iff₀ ht,one_mul]
    exact h
  linarith

theorem Test.estimate (h : Test P B f) (hp : Regulated P) (hz : z ∈ zone P) :
    ‖f z / Photon.alpha P / bridge P z‖ ≤ cost P B := by
  rw [norm_div,norm_div,cost,div_right_comm]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (norm_pos_iff.mpr (away_ne hp hz))).mpr ?_)
    (norm_nonneg _)
  rw [mul_assoc]
  exact (h.bound z hz).trans (mul_le_mul_of_nonneg_left (absorb hp hz) h.positive)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single
end
