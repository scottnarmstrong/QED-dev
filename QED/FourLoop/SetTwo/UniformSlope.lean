/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UniformSchwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The symmetric Pauli quotient of a covered function has a limit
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

def second (f : ℝ → ℂ) := limUnder (𝓝[≠] (0:ℝ)) (evenQuot f)

theorem at_origin {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (h₀ : G 0 = 0)
    (h : DifferentiableOn ℂ G (ball 0 r)) :
    Tendsto (evenQuot (fun u => G u)) (𝓝[≠] 0) (𝓝 (dslope (dslope G 0) 0 0)) := by
  let L := dslope (dslope G 0) 0
  have hd : DifferentiableOn ℂ L (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr
      ((Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr h)
  have hc := (hd.differentiableAt (ball_mem_nhds _ hr)).continuousAt.tendsto
  have hu : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have hv : Tendsto (fun u : ℝ => -(u:ℂ)) (𝓝[≠] 0) (𝓝 0) := by simpa using hu.neg
  have hh := ((hc.comp hu).add (hc.comp hv)).div_const (2:ℂ)
  rw [show (L 0 + L 0) / 2 = L 0 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hn := ofReal_ne_zero.mpr hu
  simp only [Function.comp_apply,L,dslope_of_ne _ hn,dslope_of_ne _ (neg_ne_zero.mpr hn),
    _root_.slope_def_field,h₀,sub_zero,evenQuot,ofReal_neg]
  field_simp
  ring

theorem Cover.limit {X : Type} {A : X → Prop} {F : ℝ → X → ℂ} (h : Cover A F)
    {x : X} (hx : A x) (h₀ : F 0 x = 0) :
    Tendsto (evenQuot (fun u => F u x)) (𝓝[≠] 0) (𝓝 (second (fun u => F u x))) := by
  obtain ⟨G,c,_,hg,he⟩ := h
  obtain ⟨r,hr,hb⟩ := eventually_nhds_iff_ball.mp hg
  have ha := at_origin (G:=fun z => G z x) hr (by simpa using (he.self_of_nhds x hx).trans h₀)
    (fun z hz => (hb z hz x hx).1.differentiableWithinAt)
  have hn : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have he' : evenQuot (fun u => G u x) =ᶠ[𝓝[≠] (0:ℝ)] evenQuot (fun u => F u x) := by
    filter_upwards [nhdsWithin_le_nhds he,nhdsWithin_le_nhds (hn.eventually he)] with u hu hv
    rw [evenQuot,evenQuot,hu x hx,hv x hx]
  have hh := ha.congr' he'
  rwa [second,hh.limUnder_eq]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
