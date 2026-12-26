/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformSchwarz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Integrate on a common disk with a bounded mass-dependent multiplier
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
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
open QED.ChainProof.SetCMainB
open QED.ChainPilot.KS (Physical)
variable {T : ℝ} {L : ℕ}
open Metric

variable {X : Type} {A : X → Prop} {F H : ℝ → X → ℂ}

theorem integrate {f : Family L} (h : UniformDisk f) {B : ℝ}
    {ψ : X → E L → ℂ} (hψ : ∀ x, A x → Continuous (ψ x) ∧ ∀ k, ‖ψ x k‖ ≤ B) :
    Cover A (fun u x => ∫ k, f u k * ψ x k) := by
  obtain ⟨G,⟨g,hg,hu⟩,he⟩ := h
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hu
  let q := fun k => g k * B
  have hq : Integrable q := hg.mul_const _
  let J (x : X) (z : ℂ) (k : E L) := G z k * ψ x k
  have held (x) (hx : A x) (z) (hz : z ∈ ball (0:ℂ) r) :
      Continuous (J x z) ∧ ∀ k, DifferentiableAt ℂ (fun v => J x v k) z ∧ ‖J x z k‖ ≤ q k := by
    refine ⟨(hb z hz).1.mul (hψ x hx).1,?_⟩
    intro k
    obtain ⟨hd,hn⟩ := (hb z hz).2 k
    refine ⟨hd.mul_const _,?_⟩
    unfold J
    rw [norm_mul]
    exact mul_le_mul hn ((hψ x hx).2 k) (norm_nonneg _) ((norm_nonneg _).trans hn)
  refine ⟨fun z x => ∫ k, J x z k, ∫ k, ‖q k‖,integral_nonneg fun _ => norm_nonneg _,?_,?_⟩
  · filter_upwards [ball_mem_nhds _ hr] with z hz
    intro x hx
    have hh := held x hx z hz
    refine ⟨(PowerCounting.Controlled.interior hq (held x hx) hz).2.differentiableAt,?_⟩
    apply norm_integral_le_of_norm_le hq.norm
    exact ae_of_all _ fun k => ((hh.2 k).2.trans (le_abs_self _))
  · exact Eventually.of_forall fun u _ _ => by simp only [J,he]

def W (m : ℝ) (j : Idx) (u : ℝ) :=
  pauliWt m (curveMomentum m u) (restMomentum m) j.1 j.2.1 j.2.2

theorem weight (m : ℝ) (j : Idx) : Cover A (fun u _ => W m j u) := by
  obtain ⟨p,_,hp⟩ := isUPoly_pauliWt (ι:=Unit) m j ()
  apply Cover.local_fn (g:=fun z => p.eval z / (1-z^2)^4)
  · have hn : ∀ᶠ z in 𝓝 (0:ℂ), 1-z^2 ≠ 0 :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).eventually_ne (by simp)
    filter_upwards [hn] with z hz
    exact (p.differentiable z).div (by fun_prop) (pow_ne_zero _ hz)
  · have hn : ∀ᶠ u in 𝓝 (0:ℝ), wt u ≠ 0 := by
      have hc : ContinuousAt wt 0 := by unfold wt; fun_prop
      exact hc.eventually_ne (by simp [wt])
    filter_upwards [hn,Ioo_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one] with u hu hv
    rw [← hp u hv]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hu)
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
