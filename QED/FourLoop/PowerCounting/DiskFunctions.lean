/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.DiskSelected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivatives of the self-energy, vacuum polarization and four-loop vertex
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
variable {po pi : ℝ → Fin nf → Vec} {q : ℝ → Fin na → Vec}
variable {g : Grading κ} {θ : Shift (n C)}
variable {k : ℕ} {u' v : ℝ → Vec}

def selfD (P : Params) (D : Ct) (k : ℕ) (v : ℝ → Vec) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => (1/I) * selectedD P D 1 0 (fun C _ => IsOnePI C) (2*k)
    (fun t => ![v t]) (fun t => ![v t]) (fun _ => ![]) ![i] ![j] ![]

def vacuumD (P : Params) (D : Ct) (k : ℕ) (v : ℝ → Vec) (μ ν : Fin 4) : ℂ :=
  (1/I) * selectedD P D 0 2 (fun C _ => IsOnePI C) (2*k)
    (fun _ => ![]) (fun _ => ![]) (fun t => ![v t,-v t]) ![] ![] ![μ,ν]

def vertexD (P : Params) (D : Ct)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    (K : ℕ) (u' v : ℝ → Vec) : Vertex := fun μ => Matrix.of fun i j =>
  (1/I) * selectedD P D 1 1 Sel K (fun t _ => u' t) (fun t _ => v t)
    (fun t _ => u' t - v t) (fun _ => i) (fun _ => j) (fun _ => μ)

theorem vary_self (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    (h : -(P.m+collar P)^2 < dot (v 0) (v 0)) (hv : Curve v) (i j : Fin 4) :
    Varies (fun t => self0 P D k (v t) i j) (selfD P D k v i j) := by
  unfold self0 selfD
  simp only [Matrix.of_apply]
  refine Varies.scale _ (vary_selected (fun C _ => IsOnePI C) ?_)
  intro N κ C g hg hc
  exact vary0 hp (.of_one hc (by decide)) (ninth hd hc (by decide) (g:=g) (by omega) _)
    (self_clear hp hc ((size_le g).trans (by omega)) h) hv.self_path _ _ _

theorem vary_vacuum (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 3)
    (h : -(lightRadius P)^2 < dot (v 0) (v 0)) (hv : Curve v) (μ ν : Fin 4) :
    Varies (fun t => vacuum0 P (cleared D 2) k (v t) μ ν)
      (vacuumD P (cleared D 2) k v μ ν) := by
  unfold vacuum0 vacuumD
  refine Varies.scale _ (vary_selected (fun C _ => IsOnePI C) ?_)
  intro N κ C g hg hc
  exact vary0 hp (.of_one hc (by decide)) (lower_sources hd hc (g:=g) (by omega) _)
    (photon_clear hp hc h) hv.photon_path _ _ _

theorem vary_vertex (hp : Regulated P) (hd : OrderNine.lower P D)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction 1 1 κ → Grading κ → Prop)
    {K : ℕ} (hk : K ≤ 9)
    (hh : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 1 κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C)
    (hs : Nearby P.m (interval P 9) (u' 0) (v 0))
    (hu : Curve u') (hv : Curve v) (μ i j : Fin 4) :
    Varies (fun t => vertex0 P D Sel K (u' t) (v t) μ i j) (vertexD P D Sel K u' v μ i j) := by
  unfold vertex0 vertexD
  simp only [Matrix.of_apply]
  refine Varies.scale _ (vary_selected Sel ?_)
  intro N κ C g hg hc
  have h := hh C g hg hc
  have h₉ := hg.le.trans hk
  exact vary0 hp (.of_one h (by decide)) (ninth hd h (by decide) h₉ _)
    (small_transfer hp h ((size_le g).trans h₉) (by decide) hs) (hu.vertex_path hv) _ _ _

theorem vary_total (hp : Regulated P) (hd : OrderNine.lower P D)
    (hs : Nearby P.m (interval P 9) (u' 0) (v 0)) (hu : Curve u') (hv : Curve v) (μ i j : Fin 4) :
    Varies (fun t => total0 P D (u' t) (v t) μ i j)
      (vertexD P D (fun C _ => IsOnePI C) 9 u' v μ i j) :=
  vary_vertex hp hd _ le_rfl (fun _ _ _ h => h) hs hu hv _ _ _

end
end QED.PowerCounting
end
