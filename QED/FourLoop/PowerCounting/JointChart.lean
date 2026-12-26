/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All momentum routings depend jointly on the external variables
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

variable {r : ℕ}

open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}

def Chart (u : Data r → Vec) := Lift (fun t => cv (u t))

namespace Chart

variable {u v : Data r → Vec}

theorem const (p : Vec) : Chart (r:=r) (fun _ => p) := Lift.const _

theorem add (hu : Chart u) (hv : Chart v) : Chart (fun t => u t + v t) := by
  simp only [Chart,cv_add]
  exact Lift.add hu hv

theorem sub (hu : Chart u) (hv : Chart v) : Chart (fun t => u t - v t) := by
  simp only [Chart,cv_sub]
  exact Lift.sub hu hv

theorem ite (hu : Chart u) (hv : Chart v) (p : Prop) [Decidable p] :
    Chart (fun t => if p then u t else v t) := by by_cases h : p <;> simp [h,hu,hv]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Data r → Vec)
    (h : ∀ i, Chart (f i)) : Chart (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (r:=r) (0:Vec)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem port (i : Fin r) : Chart (fun t : Data r => t i) :=
  ⟨fun y => y i,differentiable_apply _,fun _ => rfl⟩

theorem eval {d : ℕ} {f : Vec → ℂ} (hu : Chart u) (hf : AffPoly d f) :
    Lift (fun t => f (u t)) := by
  obtain ⟨U,hU,he⟩ := hu
  obtain ⟨hx,hd,_⟩ := extension_spec hf
  exact ⟨extension hf ∘ U,hd.comp hU,fun t => by rw [Function.comp_apply,he,hx]⟩

end Chart

variable {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}

structure ExternalChart (po pi : Data r → Fin nf → Vec) (q : Data r → Fin na → Vec) : Prop where
  outgoing : ∀ i, Chart (fun t => po t i)
  incoming : ∀ i, Chart (fun t => pi t i)
  probes : ∀ j, Chart (fun t => q t j)

theorem ExternalChart.ext (h : ExternalChart po pi q) (v : Fin N) :
    Chart (fun t => externalMomentum C (po t) (pi t) (q t) v) := by
  unfold externalMomentum
  exact ((Chart.sum _ _ fun i => (h.incoming i).ite (.const _) _).add
    (Chart.sum _ _ fun j => (h.probes j).ite (.const _) _)).sub
    (Chart.sum _ _ fun i => (h.outgoing i).ite (.const _) _)

theorem ExternalChart.line (h : ExternalChart po pi q) (i : Line C) :
    Chart (fun t => extPart C (po t) (pi t) (q t) i) := by
  unfold extPart
  exact (Chart.const _).ite (Chart.sum _ _ fun v => h.ext (C:=C) v) _

theorem open_chart {F : Type} {Φ : Lepton.Flavors F} {θ : Shift (n C)}
    (h : Clear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalChart po pi q) :
    ∀ᶠ t in 𝓝 (0:Data r), Clear P Φ (po t) (pi t) (q t) C θ := by
  choose m δ hg hM using h.allowance
  let y (t : Data r) := extPart C (po t) (pi t) (q t)
  have hh : ∀ᶠ t in 𝓝 (0:Data r), ∀ i, ‖cv (y t i) - cv (y 0 i)‖ ≤ room (δ i) (m i) (y 0 i) :=
    eventually_all.mpr fun i => close_vec (k:=fun t => cv (y t i))
      (Lift.continuous (hu.line i)) rfl (hg i).positive
  filter_upwards [hh] with t ht
  exact ⟨h.cont,fun i => ⟨m i,δ i/2,(hg i).stable (ht i),hM i⟩⟩

end
end QED.PowerCounting.Joint
end
