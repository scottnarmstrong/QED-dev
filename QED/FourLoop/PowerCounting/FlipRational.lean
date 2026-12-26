/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlipBudget
public import QED.FourLoop.Quadrature.AdaptiveDepth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lossless rational disc for each of the sixteen signed entries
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
open QFT.PowerSimplex.Adaptive
variable {ρ R : ℝ}

abbrev Boxes := Fin 4 → Fin 4 → Disc

def sample (P : Params) (D : Ct) (i j : Fin 4) := factor P * data P D i j
def center (b : Boxes) : ℂ := ∑ i, ∑ j, (b i j).center
def radius (b : Boxes) : ℚ := ∑ i, ∑ j, (b i j).r
def Covers (b : Boxes) (P : Params) (D : Ct) :=
  ∀ i j, (b i j).Covers (sample P D i j)
def Accept (b : Boxes) (A R : ℝ) := ‖center b - (A:ℂ)‖ + (radius b:ℝ) < R

variable {b : Boxes}

theorem sum_eq (P : Params) (D : Ct) :
    (∑ i, ∑ j, sample P D i j) = value P D := by
  simp only [value,estimate,sample,Finset.mul_sum]

theorem enclosure (h : Covers b P D) : ‖value P D - center b‖ ≤ (radius b:ℝ) := by
  rw [← sum_eq,center,radius,← Finset.sum_sub_distrib]
  push_cast
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)

theorem boxes_iff :
    (∃ b, Covers b P D ∧ Accept b A R) ↔ ‖value P D - (A:ℂ)‖ < R := by
  constructor
  · rintro ⟨b,hb,h⟩
    apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (center b) _)
    rw [add_comm]
    exact lt_of_le_of_lt (add_le_add le_rfl (enclosure hb)) h
  · intro h
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show 0 < (R - ‖value P D - (A:ℂ)‖) / 32 by linarith)
    choose b hb hb' using fun i j => approx hr (sample P D i j)
    have hc : Covers b P D := by
      intro i j
      rw [Disc.Covers,hb]
      exact (hb' i j).le.trans (half_le_self hr.le)
    refine ⟨b,hc,?_⟩
    have hrb : (radius b:ℝ) = 16 * (r:ℝ) := by
      simp [radius,hb]
      ring
    have he := enclosure hc
    rw [norm_sub_rev] at he
    unfold Accept
    linarith [norm_sub_le_norm_sub_add_norm_sub (center b) (value P D) (A:ℂ)]

end
end QED.PowerCounting.SpinFlip
end
