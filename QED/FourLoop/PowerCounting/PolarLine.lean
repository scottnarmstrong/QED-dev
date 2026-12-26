/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The zero-momentum insertion is the charge-weighted derivative of a propagator
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Polarization
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.Graded QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.OrderNine
open QED.Numerical.Level QED.GradedProof.RPi4
open QED.PowerCounting.Frame
open Matrix QED.Dirac QED.OneLoop
open Wick (FermionVertex PhotonSlot VertexKind)
variable {N t G d s l : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 0 2 κ}
variable {P : Params} {D : Ct} {g : Grading κ}
open Minkowski (dot dot_eq)
variable {B : Env t G d s} {w : Word t G}
variable {X : Layout C G d s w.length}
open QED.TwoLoop.Bridge QED.GradedProof
open scoped Matrix.Norms.Operator

def wave (P : Params) (f : Fields) (v : Vec) := prop P 0 f (rotate v)

def tangent : Mat := (-I) • gamma 2

theorem increment (hp : Regulated P) (f : Fields) (v : Vec) (z : ℝ) :
    wave P f (slide v z) - wave P f v =
      z • (wave P f (slide v z) * tangent * wave P f v) := by
  have h : inverse P f v - inverse P f (slide v z) = z • tangent := by
    rw [companion_slide,tangent,neg_smul,smul_neg]
    abel
  rw [← Matrix.smul_mul,← Matrix.mul_smul,← h,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_assoc, wave,wave,inverse_prop hp,prop_inverse hp,Matrix.mul_one,Matrix.one_mul]

theorem wave_derivative (hp : Regulated P) (f : Fields) (v : Vec) (z : ℝ) :
    HasDerivAt (fun a => wave P f (slide v a))
      (wave P f (slide v z) * tangent * wave P f (slide v z)) z := by
  apply (hasDerivAt_iff_tendsto_slope_zero (𝕜:=ℝ) (F:=Mat)).mpr
  let F (a : ℝ) := wave P f (slide (slide v z) a) * tangent * wave P f (slide v z)
  have hf : Continuous F := by
    have h : Continuous (slide (slide v z)) := continuous_const.add (continuous_id.smul continuous_const)
    exact (((continuity_line hp f).comp h).mul continuous_const).mul continuous_const
  have h0 : F 0 = wave P f (slide v z) * tangent * wave P f (slide v z) := by
    simp only [F,slide_zero]
  rw [← h0]
  refine ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hn : a ≠ 0 := ha
  rw [slide_add,increment hp,inv_smul_smul₀ hn]

/-- The derivative, multiplied by the negative electron charge. -/
def ProbeDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SMul ℂ E]
    (P : Params) (f : ℝ → E) (b : E) (z : ℝ) :=
  ∃ a, HasDerivAt f a z ∧ (-(P.e:ℂ)) • a = b

theorem wave_probe (hp : Regulated P) (f : Fields) (v : Vec) (z : ℝ) :
    ProbeDeriv P (fun a => wave P f (slide v a))
      (wave P f (slide v z) * gaugeV P 2 * wave P f (slide v z)) z := by
  refine ⟨_,wave_derivative hp f v z,?_⟩
  rw [← Matrix.smul_mul,← Matrix.mul_smul,tangent,smul_smul,neg_mul_neg,mul_comm, gaugeV]

end
end QED.PowerCounting.Polarization
end
