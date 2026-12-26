/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneCombine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The set of planes with uniform propagator bounds is open
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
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
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {F : Type} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {q : Line C → Vec} {A : ℂ → Mat}

def Good (P : Params) (Φ : Lepton.Flavors F) (q : Line C → Vec) (U : Mat) :=
  ∀ i, ∃ K > 0, ∀ m, occurs P Φ i m → Lower U (coefficients C i) (q i) m K

def lines (q : Line C → Vec) (U : Mat) (x : Loops (n C)) :=
  fun i => point U (q i) (reading (coefficients C i) x)

theorem Good.near (h : Good P Φ q U) : ∀ᶠ V in 𝓝 U, Good P Φ q V := by
  choose b hb hl using h
  refine eventually_all.mpr fun i => ?_
  filter_upwards [nearby U (q i) (hb i)] with V hv
  exact ⟨2*b i,mul_pos (by norm_num) (hb i),fun m hm => (hl i _ hm).near (hb i) hv⟩

theorem Good.safe (h : Good P Φ q U) (x : Loops (n C)) : Safe P Φ (lines q U x) := by
  intro i m hm
  obtain ⟨_,_,hl⟩ := h i
  exact (hl m hm).ne x

theorem Good.valid (h : Good P Φ q U) (x : Loops (n C)) :
    Resolvent Φ.mass (kernels Φ 0 (fun f => lines q U x (.inl f))) :=
  resolvent Φ fun _ s => h.safe x _ _ ⟨s,rfl⟩

theorem control_integrable {G : ℂ → Loops L → ℂ} (h : Controlled G) : Integrable (G 0) := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨hc,hb⟩ := h.self_of_nhds
  exact hg.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => (hb x).2)

end
end QED.PowerCounting.Plane
end
