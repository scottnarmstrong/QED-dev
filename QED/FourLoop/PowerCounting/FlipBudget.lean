/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlipSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sixteen-entry error budget for the soft coefficient
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.SpinFlip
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
open Matrix QED.Dirac QED.OneLoop
open QED.ChainProof
open QED.TwoLoop.PauliZero (restMomentum)
variable {m t e : ℝ} {V : OrderNine.Vertex} {F : ℂ × ℂ}
open QED.ChainProof.SetECtNumLink (linkProj)
open Joint (Transforms)

abbrev Block := Fin 4 → Fin 4 → ℂ
abbrev Radius := Fin 4 → Fin 4 → ℝ

def rates (W : OrderNine.Vertex) (μ : Fin 4) : Fin 4 → ℂ :=
  ![W μ 0 1,W μ 0 3,W μ 2 1,W μ 2 3]

def centers (V : OrderNine.Vertex) (μ : Fin 4) : Fin 4 → ℂ :=
  ![V μ 0 2,V μ 2 2,V μ 3 1,V μ 3 3]

def block (V W : OrderNine.Vertex) : Block :=
  ![rates W 0,-rates W 3,-centers V 0,centers V 3]

def factor (P : Params) := 128 * (Real.pi:ℂ)^8 / (P.e:ℂ)^9

def estimate (P : Params) (g : Block) := factor P * ∑ i, ∑ j, g i j
def price (P : Params) (b : Radius) := ‖factor P‖ * ∑ i, ∑ j, b i j
def data (P : Params) (D : Ct) := block (base P D) (rate P D)
def value (P : Params) (D : Ct) := estimate P (data P D)

theorem total (V W : OrderNine.Vertex) :
    (∑ i, ∑ j, block V W i j) = sixteen V W := by
  simp [block,rates,centers,Fin.sum_univ_four,sixteen,movingPart,spinPart,minus]
  ring

theorem correct (hp : Regulated P) (hd : OrderNine.lower P D) (h : Transforms P D) :
    value P D = Joint.soft P D := by
  rw [value,estimate,data,total,sixteen_eq hp hd h,Joint.soft,Joint.normalization,factor]
  have he := ofReal_ne_zero.mpr hp.he
  field_simp
  ring

theorem propagate {g f : Block} {b : Radius} (P : Params)
    (h : ∀ i j, ‖f i j - g i j‖ ≤ b i j) :
    ‖estimate P f - estimate P g‖ ≤ price P b := by
  rw [estimate,estimate,price,← mul_sub,norm_mul,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)

theorem budget {g : Block} {b : Radius} {R : ℝ}
    (h : ∀ i j, ‖data P D i j - g i j‖ ≤ b i j)
    (hb : price P b + ‖estimate P g - (A:ℂ)‖ < R) :
    ‖value P D - (A:ℂ)‖ < R :=
  lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (estimate P g) _)
    (lt_of_le_of_lt (add_le_add (propagate P h) le_rfl) hb)

end
end QED.PowerCounting.SpinFlip
end
