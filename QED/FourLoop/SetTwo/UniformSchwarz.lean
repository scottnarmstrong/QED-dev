/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformDisk
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform domination of the even Pauli quotient by Schwarz's lemma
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

theorem symmetric {G : ℂ → ℂ} {r c : ℝ} (hr : 0 < r) (h₀ : G 0 = 0)
    (h : ∀ z ∈ ball (0:ℂ) r, DifferentiableAt ℂ G z ∧ ‖G z‖ ≤ c)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) r) :
    ‖G z + G (-z)‖ ≤ (2*c) * (‖z‖ / r)^2 := by
  let H (v : ℂ) := G v + G (-v)
  have h0 : H 0 = 0 := by simp [H,h₀]
  have flip {v : ℂ} (hv : v ∈ ball (0:ℂ) r) : -v ∈ ball (0:ℂ) r := by
    simpa [mem_ball] using hv
  have hd : DifferentiableOn ℂ H (ball (0:ℂ) r) := by
    intro v hv
    exact ((h v hv).1.add ((h _ (flip hv)).1.comp v differentiableAt_id.neg)).differentiableWithinAt
  have hb : Set.MapsTo H (ball (0:ℂ) r) (closedBall (H 0) (2*c)) := by
    intro v hv
    rw [mem_closedBall,h0,dist_zero_right,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (h v hv).2 (h _ (flip hv)).2)
  have ha := (h 0 (mem_ball_self hr)).1.hasDerivAt
  have hh : HasDerivAt H 0 0 := by
    have hn : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id' _).neg
    have hc : HasDerivAt G (deriv G 0) (-(0:ℂ)) := by rw [neg_zero]; exact ha
    have hs := ha.add (hc.comp 0 hn)
    simp only [mul_neg_one,add_neg_cancel] at hs
    exact hs
  have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1) hd hb
    (by simpa only [smul_zero,sub_zero,pow_one] using hh.isLittleO.norm_right) hz
  simpa only [h0,dist_zero_right] using he

variable {X : Type} {A : X → Prop} {F H : ℝ → X → ℂ}

theorem Cover.even (h : Cover A F) (h₀ : ∀ x, A x → F 0 x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u in 𝓝[≠] (0:ℝ), ∀ x, A x →
      ‖evenQuot (fun v => F v x) u‖ ≤ B := by
  obtain ⟨G,c,hc,hg,he⟩ := h
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hg
  refine ⟨c/r^2,by positivity,?_⟩
  have hn : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have hm : ∀ᶠ u : ℝ in 𝓝 0, (u:ℂ) ∈ ball (0:ℂ) r :=
    (continuous_ofReal.tendsto _).eventually (by rw [ofReal_zero]; exact ball_mem_nhds _ hr)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds he,
    nhdsWithin_le_nhds (hn.eventually he),nhdsWithin_le_nhds hm] with u hu ha hk hm
  intro x hx
  have hz : G 0 x = 0 := by simpa [h₀ x hx] using he.self_of_nhds x hx
  have hh := symmetric (G:=fun z => G z x) hr hz (fun z h => hb z h x hx) hm
  have hu' : 0 < ‖(u:ℂ)‖ := norm_pos_iff.mpr (ofReal_ne_zero.mpr hu)
  rw [evenQuot,← ha x hx,← hk x hx,ofReal_neg,norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  calc
    _ ≤ (2*c) * (‖(u:ℂ)‖/r)^2 / (2 * ‖(u:ℂ)‖^2) :=
      div_le_div_of_nonneg_right hh (by positivity)
    _ = _ := by field_simp
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
