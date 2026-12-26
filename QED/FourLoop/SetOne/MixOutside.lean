/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixHolomorphic

/-!
# The remaining electron line and its three external photon propagators
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {Y : Type} {u s : ℝ}


structure Outer (O : Mom → ℂ) (u : ℝ) : Prop where
  diff : ∀ {z}, z ∈ rotRect u → ∀ k, DifferentiableAt ℂ O (tilt z k)
  rect : ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ rotRect u, ∀ t : ℝ,
    ‖O (arg z t w)‖ ≤ C * (height t^12)⁻¹
  rot : ∀ s : ℝ, 0 < s → s < u → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Vec,
    ‖O (tilt (1+s*I) k)‖ ≤ C * (height k^12)⁻¹

def frame (p' p : Vec) (t : Ends) (d : Keys) : Energy.Data 0 0 :=
  ⟨p,p'-p,t.1,t.2.1,t.2.2,d.1.1,d.1.2,![],![],![]⟩

def leader (P : Params) (d : Keys) : ℂ :=
  norm 1 * ((I*P.e)^3 * (1/I)^2) *
    (I^2 * ((1/I*(Minkowski.metric d.1.1 d.2.1.1:ℂ)) *
      (1/I*(Minkowski.metric d.2.1.2 d.2.2.1:ℂ)) * (1/I*(Minkowski.metric d.2.2.2 d.1.2:ℂ))))

def startC (P : Params) (E : Energy.Data 0 0) (c : ℂ) (k : Mom) :=
  c * (Energy.spin E P (-k) * Energy.delta P (-k)^3)

theorem light_cv (P : Params) (k : Vec) (a b : Id) :
    light P k a b = 1/I * (Minkowski.metric a b : ℂ) * Energy.delta P (-cv k) := by
  rw [← light_neg,light,← phC_cv,phC,cv_neg,Energy.delta,mul_assoc]

theorem along_eq (P : Params) (p' p : Vec) (t : Ends) (d : Keys) :
    along P p' p t d = startC P (frame p' p t d) (leader P d) ∘ cv := by
  funext k
  have e : Energy.spin (frame p' p t d) P (-cv k) =
      Spectral.spinor P p' p (-k) t.2.2 t.1 t.2.1 d.1.1 d.1.2 := by
    unfold Energy.spin frame outerChainC Spectral.spinor
    simp only [← cv_add,← cv_neg,← cv_sub,epC_cv,add_sub_cancel]
  simp only [along,outer,Spectral.Path.op,links,light_cv,Function.comp_apply,startC,e,leader]
  ring

theorem start_diff (he : 0 < P.ε) (E : Energy.Data 0 0) (c : ℂ)
    (h₁ : u * E.p 0 ^ 2 ≤ P.ε/4) (h₂ : u * (E.p 0 + E.transfer 0)^2 ≤ P.ε/4)
    {z : ℂ} (hz : z ∈ rotRect u) (k : Vec) :
    DifferentiableAt ℂ (startC P E c) (tilt z k) := by
  let f : Mom → Fin 1 → Mom := fun x _ => -x
  have hd : DifferentiableAt ℂ f (tilt z k) :=
    differentiableAt_pi.mpr fun i => differentiableAt_id.neg
  have hg : Energy.Good E P (f (tilt z k)) := by
    have eq : f (tilt z k) = rotate z (fun _ => -k 0) (fun _ => -Fin.tail k) :=
      funext fun i => (arg_neg z _ _).symm
    rw [eq]
    exact Energy.good E P he h₁ h₂ hz _ _
  have h := (Energy.spin_diff E P hg).mul ((Energy.delta_diff E P hg).pow 3)
  exact (h.comp (tilt z k) hd).const_mul _

end

end QED.ChainPilot.Mixed
end
