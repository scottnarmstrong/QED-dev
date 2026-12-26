/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalComplete
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common holomorphic disk for a family of spectral responses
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

def Cover {X : Type} (A : X → Prop) (F : ℝ → X → ℂ) :=
  ∃ (G : ℂ → X → ℂ) (c : ℝ), 0 ≤ c ∧
    (∀ᶠ z in 𝓝 (0:ℂ), ∀ x, A x → DifferentiableAt ℂ (fun w => G w x) z ∧ ‖G z x‖ ≤ c) ∧
    (∀ᶠ u : ℝ in 𝓝 (0:ℝ), ∀ x, A x → G u x = F u x)

variable {X : Type} {A : X → Prop} {F H : ℝ → X → ℂ}

namespace Cover

theorem congr (h : Cover A F) (e : ∀ u x, A x → H u x = F u x) : Cover A H := by
  obtain ⟨G,c,hc,hg,he⟩ := h
  exact ⟨G,c,hc,hg,he.mono (fun u hu x hx => (hu x hx).trans (e u x hx).symm)⟩

theorem add (h : Cover A F) (k : Cover A H) : Cover A (fun u x => F u x + H u x) := by
  obtain ⟨G,c,hc,hg,he⟩ := h
  obtain ⟨J,b,hb,hj,hf⟩ := k
  refine ⟨fun z x => G z x + J z x,c+b,add_nonneg hc hb,?_,?_⟩
  · filter_upwards [hg,hj] with z h₁ h₂
    intro x hx
    exact ⟨(h₁ x hx).1.add (h₂ x hx).1,
      (norm_add_le _ _).trans (add_le_add (h₁ x hx).2 (h₂ x hx).2)⟩
  · filter_upwards [he,hf] with u h₁ h₂
    exact fun x hx => congrArg₂ (· + ·) (h₁ x hx) (h₂ x hx)

theorem mul (h : Cover A F) (k : Cover A H) : Cover A (fun u x => F u x * H u x) := by
  obtain ⟨G,c,hc,hg,he⟩ := h
  obtain ⟨J,b,hb,hj,hf⟩ := k
  refine ⟨fun z x => G z x * J z x,c*b,mul_nonneg hc hb,?_,?_⟩
  · filter_upwards [hg,hj] with z h₁ h₂
    intro x hx
    refine ⟨(h₁ x hx).1.mul (h₂ x hx).1,?_⟩
    rw [norm_mul]
    exact mul_le_mul (h₁ x hx).2 (h₂ x hx).2 (norm_nonneg _) hc
  · filter_upwards [he,hf] with u h₁ h₂
    exact fun x hx => congrArg₂ (· * ·) (h₁ x hx) (h₂ x hx)

theorem const (c : ℂ) : Cover A (fun _ _ => c) :=
  ⟨fun _ _ => c,‖c‖,norm_nonneg _,Eventually.of_forall fun _ _ _ => ⟨differentiableAt_const _,le_rfl⟩,
    Eventually.of_forall fun _ _ _ => rfl⟩

theorem scalar (c : ℂ) (h : Cover A F) : Cover A (fun u x => c * F u x) := (const c).mul h

theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ → X → ℂ} (h : ∀ i, Cover A (f i)) :
    Cover A (fun u x => ∑ i, f i u x) := by
  classical
  suffices ∀ s : Finset ι, Cover A (fun u x => ∑ i ∈ s, f i u x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (A:=A) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem local_fn {f : ℝ → ℂ} {g : ℂ → ℂ}
    (hd : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ g z)
    (h : ∀ᶠ u : ℝ in 𝓝 (0:ℝ), g u = f u) : Cover A (fun u _ => f u) := by
  have he : ∀ᶠ z in 𝓝 (0:ℂ), ‖g z‖ < ‖g 0‖+1 :=
    hd.self_of_nhds.continuousAt.norm.eventually_lt continuousAt_const (by simp)
  exact ⟨fun z _ => g z,‖g 0‖+1,by positivity,(hd.and he).mono fun _ h _ _ => ⟨h.1,h.2.le⟩,
    h.mono fun _ h _ _ => h⟩
end Cover
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Uniform
end
