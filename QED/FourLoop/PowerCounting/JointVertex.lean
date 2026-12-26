/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointSelected
public import QED.ChainProof.SetECtSmoothFermion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local smoothness of each selected vertex through order nine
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

theorem vertex (hp : Regulated P) (hd : OrderNine.lower P D)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    {K : ℕ} (hk : K ≤ 9)
    (hh : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    (hs : VertexRegion P (u' 0) (v 0)) (hu : Chart u') (hv : Chart v) (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun t => vertex0 P D Sel K (u' t) (v t) μ i j) 0 := by
  unfold vertex0
  simp only [Matrix.of_apply]
  refine DifferentiableAt.const_mul (selected Sel ?_) _
  intro N κ C g hg hc
  have he := hh C g hg hc
  exact differentiate hp (.of_one he (by decide)) (ninth hd he (by decide) (hg.le.trans hk) _)
    (hs.clear hp he) (hu.vertex_path hv) _ _ _

theorem translate {f : Data r → ℂ} {x : Data r}
    (h : DifferentiableAt ℝ (fun y => f (x+y)) 0) : DifferentiableAt ℝ f x := by
  have hd := (differentiableAt_id (𝕜:=ℝ) (x:=x)).sub_const x
  rw [← sub_self x] at h
  simpa [Function.comp_def] using h.comp (f:=fun y => y - x) x hd

theorem pair (hp : Regulated P) (hd : OrderNine.lower P D)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    {K : ℕ} (hk : K ≤ 9)
    (hh : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    {x : Data 2} (hs : VertexRegion P (x 0) (x 1)) (μ i j : Fin 4) :
    DifferentiableAt ℝ (fun y : Data 2 => vertex0 P D Sel K (y 0) (y 1) μ i j) x := by
  apply translate
  exact vertex hp hd Sel hk hh (by simpa using hs)
    ((Chart.const (x 0)).add (Chart.port 0)) ((Chart.const (x 1)).add (Chart.port 1)) μ i j

theorem open_region {x : Data 2} (hs : VertexRegion P (x 0) (x 1)) :
    ∀ᶠ y : Data 2 in 𝓝 x, VertexRegion P (y 0) (y 1) := by
  have line (i : Fin 2) : Continuous (fun y : Data 2 => dot (y i) (y i)) := by
    simp only [dot_eq]
    fun_prop
  have sub : Continuous (fun y : Data 2 => dot (y 0-y 1) (y 0-y 1)) := by
    simp only [dot_eq]
    fun_prop
  exact ((line 0).continuousAt.eventually (lt_mem_nhds hs.1)).and
    (((line 1).continuousAt.eventually (lt_mem_nhds hs.2.1)).and
      (sub.continuousAt.eventually (lt_mem_nhds hs.2.2)))

theorem at_rest (hp : Regulated P) :
    VertexRegion P (restMomentum P.m) (restMomentum P.m) := by
  apply spacelike hp <;> simp [restMomentum,dot_eq,pow_two]

theorem smooth (hp : Regulated P) (hd : OrderNine.lower P D)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    {K : ℕ} (hk : K ≤ 9)
    (hh : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C) :
    SmoothVertex P.m (fun ε => familyVertex {P with ε} (OrderNine.flavors P) D Sel K) := by
  intro μ i j
  let x : Data 2 := pairY (restMomentum P.m) (restMomentum P.m)
  have h : VertexRegion P (x 0) (x 1) := at_rest hp
  refine ⟨fun y => vertex0 P D Sel K (y 0) (y 1) μ i j,?_,pair hp hd Sel hk hh h μ i j⟩
  filter_upwards [open_region h] with y hy
  exact Network.family hp hd Sel hk hh hy μ i j

theorem ninth_smooth (hp : Regulated P) (hd : OrderNine.lower P D) :
    SmoothVertex P.m (fun ε =>
      familyVertex {P with ε} (OrderNine.flavors P) D (fun C _ => IsOnePI C) 9) :=
  smooth hp hd _ le_rfl fun _ _ _ h => h

end
end QED.PowerCounting.Joint
end
