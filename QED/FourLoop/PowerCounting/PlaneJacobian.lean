/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous real change of frame on every independent loop
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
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
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}

def loopMap (L : ℕ) (M : RealMat) : Loops L →ₗ[ℝ] Loops L :=
  LinearMap.pi fun i => (Matrix.toLin' M).comp (LinearMap.proj i)

theorem det_loop (M : RealMat) (L : ℕ) : (loopMap L M).det = M.det ^ L := by
  unfold loopMap
  rw [LinearMap.det_pi (fun _ : Fin L => Matrix.toLin' M)]
  simp [LinearMap.det_toLin']

theorem simultaneous (h : M.det ≠ 0) (f : Loops L → ℂ) :
    (∫ x, f (act M x)) = ((|M.det| ^ L)⁻¹:ℝ) • ∫ x, f x := by
  have h₀ : (loopMap L M).det ≠ 0 := by rw [det_loop]; exact pow_ne_zero _ h
  let e : Loops L ≃L[ℝ] Loops L :=
    ((loopMap L M).equivOfDetNeZero h₀).toContinuousLinearEquiv
  have he : (e : Loops L → Loops L) = loopMap L M := rfl
  have hm : MeasurableEmbedding (e : Loops L → Loops L) := e.toHomeomorph.measurableEmbedding
  have hs : Measure.map e volume =
      ENNReal.ofReal |(loopMap L M).det⁻¹| • (volume : Measure (Loops L)) := by
    rw [he]
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume h₀
  have hh := hm.integral_map (μ:=volume) f
  rw [hs,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),det_loop,abs_inv,abs_pow] at hh
  exact hh.symm

theorem read_act (a : Row L) (x : Loops L) (M : RealMat) :
    reading a (act M x) = M *ᵥ reading a x := by
  let f := Matrix.mulVecLin M
  change _ = f (reading a x)
  unfold reading
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => (f.map_smul _ _).symm

theorem lines_act (q : Line C → Vec) (U : Mat) (M : RealMat) (x : Loops (n C)) :
    lines q U (act M x) = lines q (U * cm M) x := by
  funext i
  simp only [lines,point,read_act,← cm_cv,Matrix.mulVec_mulVec]

theorem det_cm (M : RealMat) : (cm M).det = (M.det:ℂ) := by
  exact (RingHom.map_det Complex.ofRealHom M).symm

end
end QED.PowerCounting.Plane
end
