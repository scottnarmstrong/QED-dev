/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DetourClear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Routed values with sign, affine shifts and any number of loops
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Detour
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open QED.TwoLoop.Routing QED.TwoLoop.Relabel
open QED.Graded QED.OrderNine QED.ChainProof.SetANest QED.PowerCounting.Frame
variable {L N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {P : Params} {D : Ct} {g : Grading κ}
variable {po pi : Fin nf → Vec} {q : Fin na → Vec}

/-- A rational continuation test on the real slices. It is enough to test
each on a family of real prescriptions `1 + t^2`. At `t = I` the prescription
vanishes and every loop variable lies on the desired contour. -/
def Test (f : Family L) (b : Times L) (G : Loops L → ℂ) :=
  ∀ x, Continues (fun t => f (1 * prescriptionAt t) (path b x t)) (G x)

theorem routed (hp : Regulated P) (hc : External C) (hd : Shared (flavors P) D g C)
    (hn : n C = L) (e : Pins nf na) {M : ZMat L} {r : Loops L} {b : Times L}
    (hu : IsUnit M.det) (k : Loops L → Line C → Vec)
    (hk : ∀ x, k x = lineMomentum₂ C po pi q (matrixAct Vec M x + r))
    (hs : Room P (k (base b))) {c : ℂ} {f : Family L}
    (he : ∀ ε x, c * routedIntegrand {P with ε} (flavors P) D C g L pi q (k x)
      e.1 e.2.1 e.2.2 = f ε x)
    {G : Loops L → ℂ} (ht : Test f b G) :
    Integrable G ∧
      Tendsto (fun ε => c * Graded.contractionValue {P with ε} (flavors P) D C g po pi q
        e.1 e.2.1 e.2.2) (𝓝[>] 0) (𝓝 (zeta^L * ∫ x, G x)) := by
  subst L
  rw [hk] at hs
  have hclear := room hp hs
  have h := prescription P _ D g po pi q e.1 e.2.1 e.2.2 hc hd (moments hp.ha hp.hb) hclear
  let F := deformed P (flavors P) D g po pi q e.1 e.2.1 e.2.2 C (fun _ => head M r b) 0
  have hF : Integrable F := h.1
  obtain ⟨ha,hb⟩ := shift_volume hu r hF
  have hG : G = fun x => c * F (change M r x) := by
    funext x
    refine (ht x).unique ((Continues.const _).mul (evaluation e hd hclear x)) ?_
    intro t
    rw [← he,hk]
    rfl
  rw [hG]
  refine ⟨ha.const_mul _,?_⟩
  rw [integral_const_mul,hb,mul_left_comm]
  exact h.2.const_mul _

theorem custom (hp : Regulated P) (hc : External C) (hd : Shared (flavors P) D g C)
    (hn : n C = L) (e : Pins nf na) {M : ZMat L} {r : Loops L} {b : Times L}
    (hu : IsUnit M.det) (k : Loops L → Line C → Vec)
    (hcons : ∀ x, IsConserved C po pi q (k x))
    (hchord : ∀ x i, IsChord i → k x i = chordMomentum (matrixAct Vec M x + r) i)
    (hs : Room P (k (base b))) {c : ℂ} {f : Family L}
    (he : ∀ ε x, c * routedIntegrand {P with ε} (flavors P) D C g L pi q (k x)
      e.1 e.2.1 e.2.2 = f ε x)
    {G : Loops L → ℂ} (ht : Test f b G) :
    Integrable G ∧
      Tendsto (fun ε => c * Graded.contractionValue {P with ε} (flavors P) D C g po pi q
        e.1 e.2.1 e.2.2) (𝓝[>] 0) (𝓝 (zeta^L * ∫ x, G x)) :=
  routed hp hc hd hn e hu k (lineMomentum₂_of_routing k hcons M r hchord) hs he ht
end
end QED.PowerCounting.Detour
end
