/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.HostMixIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite sums and step functions under an analytic reading
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.OrderNine
open QED.ChainPilot.KS (Physical)
open scoped Real
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
noncomputable section
variable {P : Params} {f g : ℂ → ℂ} {G : Reader} {C B x y z a b s t q : ℝ}
variable {F : ℝ → ℂ → ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {u w : Ω → ℝ}

theorem Family.linear_sum (h : Family P B F) (hg : Resolvent.Rule P G)
    (S : Finset ℝ) (d : ℝ → ℝ) :
    Resolvent.Fits P (fun z => ∑ a ∈ S, (d a:ℂ) * F a z) ∧
    G (fun z => ∑ a ∈ S, (d a:ℂ) * F a z) = ∑ a ∈ S, d a * G (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using And.intro (Resolvent.Fits.constant P 0) hg.zero
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hf := (h.fits a).scale (d a)
    exact ⟨hf.add ih.1,by rw [hg.plus hf ih.1,hg.real (h.fits a) _,ih.2]⟩

theorem discretize_real (ν : Measure Ω) (q : SimpleFunc Ω ℝ) (g : ℝ → ℝ)
    (hw : Integrable w ν) :
    ∫ t, w t * g (q t) ∂ν =
      ∑ a ∈ q.range, (∫ t in q ⁻¹' {a}, w t ∂ν) * g a := by
  apply Complex.ofReal_injective
  refine (integral_ofReal (𝕜 := ℂ) (μ := ν) (f := fun t => w t * g (q t))).symm.trans ?_
  have e := Resolvent.discretize ν q (fun a => ↑(g a)) hw
  simp only [Complex.real_smul] at e
  simp only [RCLike.ofReal_mul,ofReal_mul,ofReal_sum]
  exact e

theorem Family.step (h : Family P B F) (hg : Resolvent.Rule P G)
    (hw : Integrable w ν) (q : SimpleFunc Ω ℝ) :
    G (integral ν w q F) = ∫ t, w t * G (F (q t)) ∂ν := by
  rw [discretize_real ν q (fun a => G (F a)) hw,
    ← (h.linear_sum hg q.range (fun a => ∫ t in q ⁻¹' {a}, w t ∂ν)).2]
  congr 1
  funext z
  unfold integral
  rw [Resolvent.discretize ν q (fun a => F a z) hw]
  simp only [Complex.real_smul]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift
end
