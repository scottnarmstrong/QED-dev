/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common criterion for contour passage and differentiation of a host
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

abbrev TestFn (L : ℕ) := Vec → Vec → ℝ → CLoops L → ℂ

structure Controlled (P : Params) (F : TestFn L) : Prop where
  scale : ∀ {p' p}, band P p' p →
    Passage (fun ε x => F p' p ε (fun i => cv (x i))) (fun ε x => F p' p ε (mainLine P L x))
  vary : ∀ {p' p : ℝ → Vec}, Near p' → Near p → band P (p' 0) (p 0) →
    UniformDisk fun t x => F (p' t) (p t) 0 (mainLine P L x)

namespace Controlled

variable {F G : TestFn L}

theorem congr (h : Controlled P F) (hp : Regulated P)
    (he : ∀ p' p ε w, Safe P ε w → G p' p ε w = F p' p ε w) : Controlled P G where
  scale := fun hb => (h.scale hb).congr
    (fun _ hε x => he _ _ _ _ (safe_real P hε x))
    (fun _ hε x => he _ _ _ _ (safe_final hp hε x))
  vary := fun h' h₀ hb => (h.vary h' h₀ hb).congr fun _ x => he _ _ _ _ (safe_final hp le_rfl x)

theorem scalar (c : ℂ) (h : Controlled P F) :
    Controlled P (fun p' p ε w => c * F p' p ε w) where
  scale := fun hb => (h.scale hb).scale c
  vary := fun h' h₀ hb => (h.vary h' h₀ hb).scale c

theorem sum {F : ι → TestFn L} (h : ∀ i, Controlled P (F i)) :
    Controlled P (fun p' p ε w => ∑ i, F i p' p ε w) where
  scale := fun {p' p} hb => Passage.sum Finset.univ
    (fun i ε x => F i p' p ε (fun j => cv (x j)))
    (fun i ε x => F i p' p ε (mainLine P L x)) (fun i _ => (h i).scale hb)
  vary := fun {p' p} h' h₀ hb => UniformDisk.sum Finset.univ
    (fun i t x => F i (p' t) (p t) 0 (mainLine P L x)) (fun i _ => (h i).vary h' h₀ hb)
end Controlled

def bundle (u : ι → Linear L) (N : ι → CVec → ℂ) (ms : Masses ι)
    (b : ι → ℝ) (c : ℂ) : TestFn L :=
  fun p' p ε w => c * ∏ i,
    N i (applyRow p' p w (u i)) * dProdC (b i * ε) (ms i) (applyRow p' p w (u i))

variable {u : ι → Linear L} {N : ι → CVec → ℂ} {ms : Masses ι}
    {b M : ι → ℝ} {d : ι → ℕ}

theorem control (hb : ∀ i, 0 < b i) (hl : ∀ i, ∀ m ∈ ms i, (M i)^2 ≤ m^2)
    (hg : ∀ {p' p}, band P p' p → ∀ i, At p' p (fun _ => -delta P) (u i) (M i))
    (hd : ∀ i, d i ≤ 2*(ms i).length)
    (h₁ : Integrable (factorBound (E:=ℝ) (part ∘ u) (fun i => 2*(ms i).length - d i)))
    (h₄ : Integrable (factorBound (E:=Vec) (part ∘ u) (fun i => 2*(ms i).length - d i)))
    (hN : ∀ i, Differentiable ℂ (N i))
    (hp : ∀ i, ∃ C, 0 ≤ C ∧ ∀ w, ‖N i w‖ ≤ C * (1+‖w‖)^(d i)) (c : ℂ) :
    Controlled P (bundle u N ms b c) := by
  constructor
  · intro p' p hv
    choose δ hδ using fun i => row_gap (hg hv i)
    have hh := scaled (a:=part ∘ u) (q:=fun i => ext (u i) p' p) hb
      (show Continuous (shift0 P L) from continuous_const) hl hδ hd h₁ h₄ hN hp c
    simp only [bundle,equal_lc]
    exact hh
  · intro p' p h' h hv
    choose δ hδ using fun i => row_gap (hg hv i)
    have hh := local_product (a:=part ∘ u) (q:=fun t i => ext (u i) (p' t) (p t))
      (show Continuous (shift0 P L) from continuous_const) hl hδ hd h₄ hN hp c
      (fun i => row_near h' h _)
    simp only [bundle,equal_lc,mul_zero]
    exact hh
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
