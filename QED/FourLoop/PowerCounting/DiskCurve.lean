/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial momentum paths and the affine routing data
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}

def Curve (u : ℝ → Vec) := EntireLift (fun t => cv (u t))

namespace Curve

variable {u v : ℝ → Vec}

theorem const (p : Vec) : Curve (fun _ => p) := EntireLift.const _

theorem add (hu : Curve u) (hv : Curve v) : Curve (fun t => u t + v t) := by
  simp only [Curve,cv_add]
  exact EntireLift.add hu hv

theorem sub (hu : Curve u) (hv : Curve v) : Curve (fun t => u t - v t) := by
  simp only [Curve,cv_sub]
  exact EntireLift.sub hu hv

theorem ite (hu : Curve u) (hv : Curve v) (p : Prop) [Decidable p] :
    Curve (fun t => if p then u t else v t) := by by_cases h : p <;> simp [h,hu,hv]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → Vec)
    (h : ∀ i, Curve (f i)) : Curve (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (0:Vec)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem smul (p : Vec) {g : ℝ → ℝ} (hg : EntireLift (fun t => (g t:ℂ))) :
    Curve (fun t => g t • p) := by
  obtain ⟨G,hG,he⟩ := hg
  exact ⟨fun z => G z • cv p,hG.smul (differentiable_const _),
    fun t => by funext i; simp [he,cv]⟩

theorem linear (p v : Vec) : Curve (fun t => p + t • v) :=
  (const p).add (smul v ⟨id,differentiable_id,fun _ => rfl⟩)

theorem eval {d : ℕ} {f : Vec → ℂ} (hu : Curve u) (hf : AffPoly d f) :
    EntireLift (fun t => f (u t)) := by
  obtain ⟨U,hU,he⟩ := hu
  obtain ⟨hx,hd,_⟩ := extension_spec hf
  exact ⟨extension hf ∘ U,hd.comp hU,fun t => by rw [Function.comp_apply,he,hx]⟩

end Curve

variable {po pi : ℝ → Fin nf → Vec} {q : ℝ → Fin na → Vec}

structure ExternalCurve (po pi : ℝ → Fin nf → Vec) (q : ℝ → Fin na → Vec) : Prop where
  outgoing : ∀ i, Curve (fun t => po t i)
  incoming : ∀ i, Curve (fun t => pi t i)
  probes : ∀ j, Curve (fun t => q t j)

theorem ExternalCurve.ext (h : ExternalCurve po pi q) (v : Fin N) :
    Curve (fun t => externalMomentum C (po t) (pi t) (q t) v) := by
  unfold externalMomentum
  exact ((Curve.sum _ _ fun i => (h.incoming i).ite (.const _) _).add
    (Curve.sum _ _ fun j => (h.probes j).ite (.const _) _)).sub
    (Curve.sum _ _ fun i => (h.outgoing i).ite (.const _) _)

theorem ExternalCurve.line (h : ExternalCurve po pi q) (i : Line C) :
    Curve (fun t => extPart C (po t) (pi t) (q t) i) := by
  unfold extPart
  exact (Curve.const _).ite (Curve.sum _ _ fun v => h.ext (C:=C) v) _

theorem Clear.open_path {F : Type} {Φ : Lepton.Flavors F} {θ : Shift (n C)}
    (h : Clear P Φ (po 0) (pi 0) (q 0) C θ) (hu : ExternalCurve po pi q) :
    ∀ᶠ t in 𝓝 (0:ℝ), Clear P Φ (po t) (pi t) (q t) C θ := by
  choose m δ hg hM using h.allowance
  let r (t : ℝ) := extPart C (po t) (pi t) (q t)
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ‖cv (r t i) - cv (r 0 i)‖ ≤ room (δ i) (m i) (r 0 i) :=
    eventually_all.mpr fun i => close_vec (k:=fun t => cv (r t i))
      (EntireLift.continuous (hu.line i)) rfl (hg i).positive
  filter_upwards [hh] with t ht
  exact ⟨h.cont,fun i => ⟨m i,δ i/2,(hg i).stable (ht i),hM i⟩⟩

end
end QED.PowerCounting
end
