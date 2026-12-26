/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting a free coordinate by two volume-preserving shears
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof
open scoped Matrix.Norms.Operator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [SFinite μ]
  [μ.IsAddRightInvariant]

theorem shear (d : E) (p : E → ℝ) (hm : Measurable p)
    (ht : ∀ x z, p (x + z • d) = p x + z) :
    MeasurePreserving (fun a : E × ℝ => (a.1 + a.2 • d, -p a.1))
      (μ.prod volume) (μ.prod volume) := by
  have h₁ : MeasurePreserving (fun a : ℝ × E => (a.1, a.2 + a.1 • d))
      (volume.prod μ) (volume.prod μ) :=
    (MeasurePreserving.id volume).skew_product (g:=fun z x => x + z • d)
      (measurable_snd.add (measurable_fst.smul measurable_const))
      (ae_of_all _ fun _ => (measurePreserving_add_right _ _).map_eq)
  have h₂ : MeasurePreserving (fun a : E × ℝ => (a.1, a.2 - p a.1))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g:=fun x z => z - p x)
      (measurable_snd.sub (hm.comp measurable_fst))
      (ae_of_all _ fun _ => (measurePreserving_sub_right _ _).map_eq)
  have he : (fun a : E × ℝ => (a.1 + a.2 • d, -p a.1)) =
      (fun a : E × ℝ => (a.1, a.2 - p a.1)) ∘ Prod.swap ∘
      (fun a : ℝ × E => (a.1, a.2 + a.1 • d)) ∘ Prod.swap := by
    funext a
    simp [Function.comp,ht]
  rw [he]
  exact h₂.comp (Measure.measurePreserving_swap.comp (h₁.comp Measure.measurePreserving_swap))

def window : ℝ → ℂ := (Set.Icc 0 1).indicator (fun _ => (1:ℂ))

theorem window_finite : Integrable window :=
  (integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc

theorem window_one : ∫ z, window z = 1 := by
  rw [window,integral_indicator_const _ measurableSet_Icc]
  simp [Real.volume_real_Icc]

theorem sheared_integral (d : E) (p : E → ℝ) (hm : Measurable p)
    (ht : ∀ x z, p (x + z • d) = p x + z)
    {f : E → ℂ} (hf : Integrable f μ) :
    let K := fun a : E × ℝ => f (a.1 + a.2 • d) * window (-p a.1)
    Integrable K (μ.prod volume) ∧ (∫ a, K a ∂μ.prod volume) = ∫ x, f x ∂μ := by
  have hmp := shear (μ:=μ) d p hm ht
  have hi := hf.mul_prod window_finite
  refine ⟨(hmp.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  have he := integral_map hmp.measurable.aemeasurable
    (f:=fun a : E × ℝ => f a.1 * window a.2) (by rw [hmp.map_eq];exact hi.aestronglyMeasurable)
  rw [hmp.map_eq,integral_prod_mul,window_one,mul_one] at he
  exact he.symm

/-- The primitive need not have a full-space integral. Only the derivative
needs absolute integrability, after combining all regulators and contacts. -/
theorem zero_by_lines (d : E) (p : E → ℝ) (hm : Measurable p)
    (ht : ∀ x z, p (x + z • d) = p x + z)
    {f : E → ℂ} (hf : Integrable f μ) (H : E → ℝ → ℂ)
    (hd : ∀ x z, HasDerivAt (H x) (f (x + z • d)) z)
    (ha : ∀ x, Tendsto (H x) atBot (𝓝 0)) (hb : ∀ x, Tendsto (H x) atTop (𝓝 0)) :
    (∫ x, f x ∂μ) = 0 := by
  obtain ⟨hi,he⟩ := sheared_integral d p hm ht hf
  rw [← he,integral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hi.prod_right_ae] with x hx
  have hu (z) := (hd x z).mul_const (window (-p x))
  have h := integral_of_hasDerivAt_of_tendsto hu hx
    ((ha x).mul_const _) ((hb x).mul_const _)
  exact h.trans (sub_self _)

end
end QED.PowerCounting.Polarization
end
