/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PolarScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Along the marked direction every insertion times its line has a limit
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
variable {F : Filter ℝ} (h : Infinity F)
include h

theorem leading_den (m : ℝ) (v : Vec) :
    Tendsto (fun z : ℝ => ((z:ℂ)⁻¹)^2 * denC m 0 (rotate (slide v z))) F (𝓝 1) := by
  have a := (((h.inv.pow 2).mul_const (quadratic m v:ℂ)).add
    (h.inv.const_mul (2 * (v 2 : ℂ)))).add_const 1
  have b : Tendsto (fun z : ℝ => ((z:ℂ)⁻¹)^2 * ↑(quadratic m v) +
      2 * ↑(v 2) * (z:ℂ)⁻¹ + 1) F (𝓝 1) := by
    simpa using a
  exact b.congr' (h.nz.mono fun z hz => (scale_den m v hz).symm)

theorem leading_num (m : ℝ) (v : Vec) :
    Tendsto (fun z : ℝ => (z:ℂ)⁻¹ • numC m (rotate (slide v z))) F (𝓝 (-gamma 2)) := by
  have a := (h.inv.smul (tendsto_const_nhds (x:=numC m (rotate v)))).sub_const (gamma 2)
  have b : Tendsto (fun z : ℝ => (z:ℂ)⁻¹ • numC m (rotate v) - gamma 2) F (𝓝 (-gamma 2)) := by
    simpa using a
  exact b.congr' (h.nz.mono fun z hz => (scale_num m v hz).symm)

def principal : Mat := (1/I) • (-gamma 2)

theorem leading_wave (P : Params) (f : Fields) (v : Vec) :
    Tendsto (fun z : ℝ => (z:ℂ) • wave P f (slide v z)) F (𝓝 principal) := by
  let m := (flavors P).mass f
  have b := (((leading_den h m v).inv₀ one_ne_zero).smul (leading_num h m v)).const_smul (1/I)
  rw [inv_one,one_smul] at b
  exact b.congr' (h.nz.mono fun z hz => (scale_wave P f v hz).symm)

theorem wave_limit (P : Params) (f : Fields) (v : Vec) :
    Tendsto (fun z => wave P f (slide v z)) F (𝓝 0) := by
  have b := h.inv.smul (leading_wave h P f v)
  rw [zero_smul] at b
  exact b.congr' (h.nz.mono fun z hz => inv_smul_smul₀ (ofReal_ne_zero.mpr hz) _)

theorem kinetic_limit (hu : Uniform (flavors P) D 3) (f : Fields) (v : Vec) :
    Tendsto (fun z : ℝ => (z:ℂ)⁻¹ • kinetic P D f (rotate (slide v z))) F
      (𝓝 (coupling P D • tangent)) := by
  let M := coupling P D • tangent
  have b := (h.inv.smul (tendsto_const_nhds (x:=kinetic P D f (rotate v)))).add_const M
  rw [zero_smul,zero_add] at b
  refine b.congr' (h.nz.mono fun z hz => ?_)
  dsimp only
  rw [kinetic_slide hu,smul_add,show z • M = (z:ℂ) • M from rfl,
    inv_smul_smul₀ (ofReal_ne_zero.mpr hz)]

def asymptote (P : Params) (D : Ct) (e : Step t G) : Mat :=
  if e.port.isSome then 0 else (coupling P D • tangent) * principal

theorem link_limit (hu : Uniform (flavors P) D 3) (r : Loops t) (v : Vec)
    (u : Paint s) (y : Gauge G) (e : Step t G) :
    Tendsto (fun z => link P D r (slide v z) u y e) F (𝓝 (asymptote P D e)) := by
  let f := u (.inl ())
  let p := v + realize r e.offset
  simp only [link,packet,slide_shift,asymptote]
  cases e.port with
  | some j =>
    have hn := (wave_limit h P f p).const_mul (gaugeV P (y j))
    rw [mul_zero] at hn
    exact hn
  | none =>
    refine ((kinetic_limit h hu f p).mul (leading_wave h P f p)).congr' ?_
    filter_upwards [h.nz] with z hz
    rw [Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ (ofReal_ne_zero.mpr hz)]
    rfl

end
end QED.PowerCounting.Polarization
end
