/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The kinetic contact carries the same counterterm on every flavor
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

def coupling (P : Params) (D : Ct) := ((P.e^2 * D.d₂ (flavors P).openLine 0 : ℝ):ℂ)

theorem kinetic_slide (hu : Uniform (flavors P) D 3) (f : Fields) (v : Vec) (z : ℝ) :
    kinetic P D f (rotate (slide v z)) = kinetic P D f (rotate v) +
      z • (coupling P D • tangent) := by
  rw [kinetic,kinetic,(hu f 0 (by decide)).2.1,slash_slide,coupling,tangent]
  simp only [smul_add]
  rw [add_right_comm _ _ ((-I) • _ • (1:Mat))]
  congr 1
  rw [smul_comm z,smul_comm z,smul_comm (-I)]

theorem kinetic_probe (hu : Uniform (flavors P) D 3) (f : Fields) (v : Vec) (z : ℝ) :
    ProbeDeriv P (fun a => kinetic P D f (rotate (slide v a)))
      (coupling P D • gaugeV P 2) z := by
  simp only [kinetic_slide hu]
  refine ⟨_,((hasDerivAt_id' z).smul_const (coupling P D • tangent)).const_add _,?_⟩
  rw [one_smul,smul_comm (-(P.e:ℂ)),tangent,smul_smul (-(P.e:ℂ)),neg_mul_neg,mul_comm (P.e:ℂ),gaugeV]

theorem insertion_probe (hu : Uniform (flavors P) D 3) (f : Fields) (v : Vec) (z : ℝ)
    (y : Gauge G) (p : Option (Port G)) :
    ProbeDeriv P (fun a => insertion P D f y (rotate (slide v a)) p)
      (if p.isSome then 0 else coupling P D • gaugeV P 2) z := by
  cases p with
  | some i => exact ProbeDeriv.const P (gaugeV P (y i)) z
  | none => exact kinetic_probe hu f v z

theorem link_probe (hp : Regulated P) (hu : Uniform (flavors P) D 3)
    (r : Loops t) (v : Vec) (u : Paint s) (y : Lor G) (e : Step t G) (z : ℝ) :
    let M := link P D r (slide v z) u y.1
    ProbeDeriv P (fun a => link P D r (slide v a) u y.1 e)
      (M e * M e.probe + if e.port.isSome then 0 else coupling P D • M e.probe) z := by
  let p := v + realize r e.offset
  have hh := (insertion_probe hu (u (.inl ())) p z y.1 e.port).mul (wave_probe hp (u (.inl ())) p z)
  have he (k) : insertion P D (u (.inl ())) y.1 k (some (.inl 1)) = gaugeV P 2 := by
    rw [insertion,y.2 1]
  dsimp only
  simp only [link,packet,Step.probe,he,slide_shift]
  convert hh using 1
  · rfl
  rw [add_comm (_ * _ : Mat)]
  split <;> simp only [wave,p,zero_mul,Matrix.mul_assoc,Matrix.smul_mul]

end
end QED.PowerCounting.Polarization
end
