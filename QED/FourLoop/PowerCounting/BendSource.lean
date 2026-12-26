/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendList
public import QED.FourLoop.PowerCounting.BendRead
public import QED.FourLoop.SetTwo.RayBlend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The prescription is discharged for every self-energy, direct charge and photon assignment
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
open QED.GradedProof QED.GradedProof.GEx2
open QED.Dirac QED.OneLoop
variable {m r : ℝ}
open QED.OrderNine.Campaign.Source QED.OrderNine.Campaign.Source.Reduction
open QED.OrderNine.Campaign.Source.Reduction.Lines
variable {J : Finset ℕ}

open QED.OrderNine.Campaign.Source

def source0 (P : Params) (D : Ct) (X : Reduction.External nf na) (r : Reduction.Row nf na k) :=
  (r.2.sign:ℂ) * value0 P (cleared D 2) r.2.rep r.2.grad
    X.pOut X.pIn X.kIn X.α X.β X.μ

def selfBlock (P : Params) (D : Ct) (J : Finset ℕ) (p : Vec) : M4 :=
  Matrix.of fun i j => (1/I) * (((mainRows Sigma.table).filter
    (fun r => decide (r.2.serial ∈ J))).map (source0 P D (fermionArgs p i j))).sum

def photonBlock (P : Params) (D : Ct) (J : Finset ℕ) (p : Vec) (μ ν : Fin 4) :=
  (1/I) * (((mainRows Pi.table).filter
    (fun r => decide (r.2.serial ∈ J))).map (source0 P D (photonArgs p μ ν))).sum

def vertexBlock (P : Params) (D : Ct) (L : List Gr) (p' p : Vec) : OrderNine.Vertex :=
  fun μ => Matrix.of fun i j => (1/I) * (L.map (source0 P D (args p' p μ i j))).sum

theorem self_block (hp : Regulated P) (hd : OrderNine.lower P D)
    (h : -(P.m+collar P)^2 < dot p p) (i j : Fin 4) :
    Tendsto (fun ε => Lines.s P D J ε p i j) (𝓝[>] 0) (𝓝 (selfBlock P D J p i j)) := by
  unfold Lines.s selfBlock
  simp only [Matrix.of_apply]
  refine Tendsto.const_mul _ (tendsto_list _ _ _ ?_)
  intro r _
  exact (self_passage hp (clear_lower hd) r.2.irreducible (g:=r.2.grad)
    (r.2.degree.le.trans (by decide)) h i j).limit.const_mul (r.2.sign:ℂ)

theorem photon_block (hp : Regulated P) (hd : OrderNine.lower P D)
    (h : -(lightRadius P)^2 < dot p p) (μ ν : Fin 4) :
    Tendsto (fun ε => Lines.vacuum P D J ε p μ ν) (𝓝[>] 0) (𝓝 (photonBlock P D J p μ ν)) := by
  unfold Lines.vacuum photonBlock
  refine Tendsto.const_mul _ (tendsto_list _ _ _ ?_)
  intro r _
  exact (chosen_passage ![] ![] ![μ,ν] hp (.of_one r.2.irreducible (by decide))
    (lower_sources hd r.2.irreducible (r.2.degree.le.trans (by decide)) _)
    (photon_clear hp r.2.irreducible h)).limit.const_mul (r.2.sign:ℂ)

theorem vertex_block (hp : Regulated P) (hd : OrderNine.lower P D)
    (h : Nearby P.m (interval P 9) p' p) (L : List Gr) (μ i j : Fin 4) :
    Tendsto (fun ε => output P D L ε p' p μ i j)
      (𝓝[>] 0) (𝓝 (vertexBlock P D L p' p μ i j)) := by
  unfold output vertexBlock
  simp only [Matrix.of_apply]
  refine Tendsto.const_mul _ (tendsto_list _ _ _ ?_)
  intro r _
  exact (contraction hp (clear_lower hd) r.2.irreducible
    (r.2.degree.le.trans (by decide)) h i j μ).const_mul (r.2.sign:ℂ)

end
end QED.PowerCounting
end
