/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendSelf
public import QED.FourLoop.Statement.LevelThree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit limits for every matrix in the counterterm problem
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

def self0 (P : Params) (D : Ct) (k : ℕ) (p : Vec) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun α β => (1 / I) *
    selected0 P D 1 0 (fun C _ => IsOnePI C) (2*k) ![p] ![p] ![] ![α] ![β] ![]

def vacuum0 (P : Params) (D : Ct) (k : ℕ) (p : Vec) (μ ν : Fin 4) : ℂ :=
  (1 / I) * selected0 P D 0 2 (fun C _ => IsOnePI C) (2*k) ![] ![] ![p,-p] ![] ![] ![μ,ν]

def charge0 (P : Params) (D : Ct) (k : ℕ) (p : Vec) : OrderNine.Vertex :=
  vertex0 P D (fun C _ => IsOnePI C) (2*k+1) p p

theorem clear_lower (hd : OrderNine.lower P D) : OrderNine.lower P (cleared D 2) :=
  (isRenormalizedThrough_congr (below D 2 0) P _ _).mpr hd

theorem self_limit (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    (h : -(P.m+collar P)^2 < dot p p) (i j : Fin 4) :
    Tendsto (fun ε => selfEnergyPart {P with ε} (OrderNine.flavors P) D electron k p i j)
      (𝓝[>] 0) (𝓝 (self0 P D k p i j)) := by
  refine Tendsto.const_mul (1 / I) (selected_pass (P:=P) (D:=D) (fun C _ => IsOnePI C)
    (K:=2*k) (po:=![p]) (pi:=![p]) (q:=![]) (a:=![i]) (b:=![j]) (μ:=![]) ?_)
  intro N κ C g hg hc
  exact (self_passage hp hd hc (g:=g) (by omega) h i j).limit

theorem vacuum_limit (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 3)
    (h : -(lightRadius P)^2 < dot p p) (μ ν : Fin 4) :
    Tendsto (fun ε => vacuumPolarizationPart {P with ε} (OrderNine.flavors P) (cleared D 2) k p μ ν)
      (𝓝[>] 0) (𝓝 (vacuum0 P (cleared D 2) k p μ ν)) := by
  refine Tendsto.const_mul (1 / I) (selected_pass (P:=P) (D:=cleared D 2) (fun C _ => IsOnePI C)
    (K:=2*k) (po:=![]) (pi:=![]) (q:=![p,-p]) (a:=![]) (b:=![]) (μ:=![μ,ν]) ?_)
  intro N κ C g hg hc
  exact (chosen_passage ![] ![] ![μ,ν] hp (.of_one hc (by decide))
    (lower_sources hd hc (g:=g) (by omega) _) (photon_clear hp hc h)).limit

theorem charge_limit (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    (h : dot p p = -P.m^2) (ht : 0 < p 0) (μ i j : Fin 4) :
    Tendsto (fun ε => vertexPart {P with ε} (OrderNine.flavors P) D electron k p p μ i j)
      (𝓝[>] 0) (𝓝 (charge0 P D k p μ i j)) :=
  family_pass hp hd (fun C _ => IsOnePI C) (K:=2*k+1) (by omega) (fun _ _ _ h => h)
    (.same (interval_pos hp (by decide)) h ht) μ i j

theorem charge_sandwich (hp : Regulated P) (hd : OrderNine.lower P D) (hk : k ≤ 4)
    (h : dot p p = -P.m^2) (ht : 0 < p 0) (μ : Fin 4) (u w : Fin 4 → ℂ) :
    Tendsto (fun ε => w ⬝ᵥ (vertexPart {P with ε} (OrderNine.flavors P) D electron k p p μ *ᵥ u))
      (𝓝[>] 0) (𝓝 (w ⬝ᵥ (charge0 P D k p μ *ᵥ u))) := by
  simp only [Matrix.mulVec,dotProduct]
  exact tendsto_finsetSum _ fun i _ =>
    (tendsto_finsetSum _ fun j _ => (charge_limit hp hd hk h ht μ i j).mul_const (u j)).const_mul (w i)

end
end QED.PowerCounting
end
