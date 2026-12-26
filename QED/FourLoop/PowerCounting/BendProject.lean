/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendInputs
public import QED.FourLoop.Statement.OrderNineReduced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The remaining finite matrix test and the scalar projection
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
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.ChainProof.SetANestedAt
variable {k : ℕ} {s a c b : ℝ}
open QED.OneLoop QED.GradedProof.X2
variable {G : ℂ → Prop} {V : Vertex} {Q : ℝ} {E : Ct}

def pair0 (P : Params) (p' p : Vec) (V : Vertex) : ℂ × ℂ :=
  (formFactorProj₁ P.e P.m p' p V, formFactorProj₂ P.e P.m p' p V)

def projected (P : Params) (p' p : Vec) (V : Vertex) (G : ℂ → Prop) : Prop :=
  IsFormFactorPair P.e P.m p' p V (pair0 P p' p V) ∧ G (observable P (pair0 P p' p V))

theorem proj_eq (hp : Regulated P) (hs : shell P.m Q p' p)
    {F : ℂ × ℂ} (hF : IsFormFactorPair P.e P.m p' p V F) : F = pair0 P p' p V :=
  eq_formFactorProj_of_isFormFactorPair hp.he hp.hm.ne' hs.1 hs.2.1 hs.2.2.2.2.1 hF

theorem projected_iff (hp : Regulated P) (hs : shell P.m Q p' p) :
    test P p' p V G ↔ projected P p' p V G := by
  constructor
  · rintro ⟨⟨F,h⟩,hw⟩
    have he := proj_eq hp hs h
    rw [he] at h
    exact ⟨h,hw _ h⟩
  · rintro ⟨h,hw⟩
    exact ⟨⟨_,h⟩,fun F hF => (proj_eq hp hs hF).symm ▸ hw⟩

theorem unique_total (hp : Regulated P) (hd : OrderNine.lower P D)
    (h : Nearby P.m (interval P 9) p' p) (hv : OrderNine.limit P D p' p V) :
    V = total0 P D p' p := by
  funext μ
  exact Matrix.ext fun i j => tendsto_nhds_unique (hv μ i j) (ninth_limit hp hd h μ i j)

theorem total_change0 (hp : Regulated P) (hd : through P D) (he : through P E)
    (h : Nearby P.m (interval P 9) p' p) :
    total0 P D p' p = total0 P E p' p + tree P D E := by
  symm
  apply unique_total hp hd.lower h
  intro μ i j
  change Tendsto (fun ε => OrderNine.total P D p' p ε μ i j) _ _
  simp only [total_change (hp.agree_three hd he),Pi.add_apply,Matrix.add_apply]
  exact (ninth_limit hp he.lower h μ i j).add tendsto_const_nhds

theorem projected_move (hp : Regulated P) (hd : through P D) (he : through P E)
    (hs : shell P.m (interval P 9) p' p) (hw : projected P p' p (total0 P E p' p) G) :
    projected P p' p (total0 P D p' p) G := by
  rw [total_change0 hp hd he (.of_shell hs)]
  have hh : IsFormFactorPair P.e P.m p' p (total0 P E p' p + tree P D E)
      ((pair0 P p' p (total0 P E p' p)).1 + OrderNine.delta P D E,
        (pair0 P p' p (total0 P E p' p)).2) := isFormFactorPair_add_gamma hw.1 _
  unfold projected
  rw [← proj_eq hp hs hh]
  exact ⟨hh,hw.2⟩

end
end QED.PowerCounting
end
