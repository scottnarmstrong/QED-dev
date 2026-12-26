/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading propagator asymptotics on each translated fiber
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

theorem quadratic_slide (m : ℝ) (v : Vec) (z : ℝ) :
    quadratic m (slide v z) = quadratic m v + 2 * v 2 * z + z ^ 2 := by
  have h1 : dir 1 = 0 := rfl
  have h3 : dir 3 = 0 := rfl
  simp only [quadratic,sq3,Fin.sum_univ_three,Fin.tail,slide,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,show (0 : Fin 3).succ = 1 from rfl,show (1 : Fin 3).succ = 2 from rfl,
    show (2 : Fin 3).succ = 3 from rfl,h1,h3,dir_zero,dir_two]
  ring

theorem scale_den (m : ℝ) (v : Vec) {z : ℝ} (hz : z ≠ 0) :
    ((z:ℂ)⁻¹)^2 * denC m 0 (rotate (slide v z)) =
      ((z:ℂ)⁻¹)^2 * ↑(quadratic m v) + 2 * ↑(v 2) * (z:ℂ)⁻¹ + 1 := by
  rw [quadratic_den,quadratic_slide]
  push_cast
  have hn := ofReal_ne_zero.mpr hz
  field_simp

theorem scale_num (m : ℝ) (v : Vec) {z : ℝ} (hz : z ≠ 0) :
    (z:ℂ)⁻¹ • numC m (rotate (slide v z)) =
      (z:ℂ)⁻¹ • numC m (rotate v) - gamma 2 := by
  have hd : z • gamma 2 = (z:ℂ) • gamma 2 := rfl
  rw [numC,slash_slide,hd,← sub_sub,smul_sub,inv_smul_smul₀ (ofReal_ne_zero.mpr hz)]
  rfl

theorem scale_wave (P : Params) (f : Fields) (v : Vec) {z : ℝ} (hz : z ≠ 0) :
    (z:ℂ) • wave P f (slide v z) =
      (1/I) • ((((z:ℂ)⁻¹)^2 * denC ((flavors P).mass f) 0 (rotate (slide v z)))⁻¹ •
        ((z:ℂ)⁻¹ • numC ((flavors P).mass f) (rotate (slide v z)))) := by
  rw [wave,prop,epC,smul_comm (z:ℂ)]
  congr 1
  rw [smul_smul,smul_smul,_root_.mul_inv_rev,inv_pow,inv_inv]
  congr 1
  have hn := ofReal_ne_zero.mpr hz
  field_simp

structure Infinity (l : Filter ℝ) : Prop where
  nz : ∀ᶠ z in l, z ≠ 0
  inv : Tendsto (fun z : ℝ => (z:ℂ)⁻¹) l (𝓝 0)

theorem Infinity.up : Infinity atTop := by
  refine ⟨eventually_ne_atTop _,?_⟩
  simpa only [Function.comp_def,ofReal_zero,ofReal_inv] using
    (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))

theorem Infinity.down : Infinity atBot := by
  refine ⟨eventually_ne_atBot _,?_⟩
  simpa only [Function.comp_def,ofReal_zero,ofReal_inv] using
    (continuous_ofReal.tendsto 0).comp (tendsto_inv_atBot_zero (𝕜:=ℝ))

end
end QED.PowerCounting.Polarization
end
