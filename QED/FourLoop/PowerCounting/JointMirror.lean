/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointVertex
public import QED.ChainProof.GradedMirrorConj
public import QED.ChainProof.SetAPauliLinkGen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirror symmetry and the one transformation law needed at order nine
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
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
variable {po pi : Data r → Fin nf → Vec} {q : Data r → Fin na → Vec}
variable {g : Grading κ} {θ : Shift (n C)}
variable {k : ℕ} {u' v : Data r → Vec}
open Network
open QED.GradedProof.X1D (pairY)
open QED.TwoLoop.PauliZero (restMomentum)
open QED.ChainProof QED.ChainProof.SetEFixed QED.ChainProof.SetECtSmooth
open QED.TwoLoop.LimitCovariance QED.Dirac QED.ChainProof.SetECtNumLink
open Matrix

theorem mirror (P : Params) (D : Ct) : IsMirrorRel P.m (OrderNine.limit P D) := by
  intro p' p _ V W hv hw μ
  refine chargeConj_lim_eq_of_eventually
    (X:=fun ε => familyVertex {P with ε} (OrderNine.flavors P) D (fun C _ => IsOnePI C) 9 p' p μ)
    (Y:=fun ε => familyVertex {P with ε} (OrderNine.flavors P) D (fun C _ => IsOnePI C) 9 p p' μ)
    (hv μ) (hw μ) (.of_forall fun ε => ?_)
  exact GradedMirror.chargeConj_familyVertex {P with ε} (OrderNine.flavors P) D _
    (fun _ _ h => GradedMirror.isOnePI_ccC h) (fun _ _ h => h) _ _ _ _

def Transforms (P : Params) (D : Ct) :=
  ∀ (L : Matrix (Fin 4) (Fin 4) ℝ) (S T : Matrix (Fin 4) (Fin 4) ℂ), IsSpinLift L S T →
    ∀ p' p, IsPairQ P.m p' p → 0 < (L *ᵥ p') 0 → 0 < (L *ᵥ p) 0 → ∀ μ,
      S * total0 P D (L *ᵥ p') (L *ᵥ p) μ * T = vecAct L (total0 P D p' p) μ

theorem lift_pair {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
    (h : IsSpinLift M S T) (hs : IsPairQ P.m p' p)
    (ho : 0 < (M *ᵥ p') 0) (hi : 0 < (M *ᵥ p) 0) : IsPairQ P.m (M *ᵥ p') (M *ᵥ p) :=
  ⟨(h.dot_mulVec _ _).trans hs.1,(h.dot_mulVec _ _).trans hs.2.1,ho,hi,
    by rw [← Matrix.mulVec_sub,h.dot_mulVec];exact hs.2.2.2.2⟩

theorem covariance (hp : Regulated P) (hd : OrderNine.lower P D) :
    CovFamily P.m (OrderNine.limit P D) ↔ Transforms P D := by
  constructor
  · intro h M S T hM p' p hs ho hi
    exact h.cov M S T hM _ _ hs ho hi _ _ (Network.on_shell hp hd hs)
      (Network.on_shell hp hd (lift_pair hM hs ho hi))
  · intro h
    refine ⟨hp.hm,fun _ _ hs => ⟨_,Network.on_shell hp hd hs⟩,
      fun _ _ _ _ _ hv hw => one_limit hv hw,?_⟩
    intro M S T hM p' p hs ho hi V W hv hw μ
    rw [one_limit hv (Network.on_shell hp hd hs),
      one_limit hw (Network.on_shell hp hd (lift_pair hM hs ho hi))]
    exact h M S T hM _ _ hs ho hi μ

theorem form_factors (hp : Regulated P) (hd : OrderNine.lower P D) (h : Transforms P D)
    (hs : IsPairQ P.m p' p) {V} (hv : OrderNine.limit P D p' p V) :
    ∃! F, QED.OneLoop.IsFormFactorPair P.e P.m p' p V F := by
  have hc := (covariance hp hd).mpr h
  exact QED.OneLoop.existsUnique_isFormFactorPair_of_mirror hp.he hp.hm.ne' hs.1 hs.2.1
    hs.2.2.2.2 (hc.isLittleGroupCovariant hs hv)
    (hc.isMirrorSymmetric_of_mirrorRel (mirror _ _) hs hv)

end
end QED.PowerCounting.Joint
end
