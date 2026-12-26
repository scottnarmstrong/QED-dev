/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlipPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact separation of the Pauli and Dirac form factors by two spinor entries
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

def sandwich (w u : Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :=
  w ⬝ᵥ (M *ᵥ u)

def read (t : ℝ) (u : Fin 4 → ℂ) (V : OrderNine.Vertex) :=
  sandwich (outSpin t) u (V 0 - V 3)

def signal (t : ℝ) (V : OrderNine.Vertex) := read t (inSpin t) V

def current := gamma 0 - gamma 3
def magnetic := lorentzGen 0 1 - lorentzGen 3 1

theorem contracted (h : IsFormFactorPair e m (outgoing m t) (incoming m t) V F)
    {u : Fin 4 → ℂ} (hu : slash (incoming m t) *ᵥ u = -((m:ℂ) • u)) :
    read t u V = (e:ℂ) * (F.1 * sandwich (outSpin t) u current -
      (I / m * F.2) * ((2*m*t:ℝ):ℂ) * sandwich (outSpin t) u magnetic) := by
  have term (μ : Fin 4) :
      (∑ ν, ((Minkowski.lower (outgoing m t - incoming m t) ν : ℝ):ℂ) • lorentzGen μ ν) =
        ((2*m*t:ℝ):ℂ) • lorentzGen μ 1 := by
    rw [transfer]
    ext i j
    simp [Minkowski.lower,Minkowski.metric,Fin.sum_univ_four]
  rw [read,sandwich,Matrix.sub_mulVec,dotProduct_sub,h _ _ _ hu (out_row m t),
    h _ _ _ hu (out_row m t),term,term]
  simp only [sandwich,current,magnetic,Matrix.sub_mulVec,dotProduct_sub,
    Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  ring

theorem flip_coefficients (t : ℝ) :
    sandwich (outSpin t) (inSpin t) current = 0 ∧
    sandwich (outSpin t) (inSpin t) magnetic = I := by
  norm_num [sandwich,outSpin,inSpin,current,magnetic,lorentzGen,Matrix.mul_apply,
    gamma,mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem other_coefficients (t : ℝ) :
    sandwich (outSpin t) (otherSpin t) current = 2 ∧
    sandwich (outSpin t) (otherSpin t) magnetic = 0 := by
  norm_num [sandwich,outSpin,otherSpin,current,magnetic,lorentzGen,Matrix.mul_apply,
    gamma,mulVec,dotProduct,Fin.sum_univ_four]

theorem isolate (hm : 0 < m) (h : IsFormFactorPair e m (outgoing m t) (incoming m t) V F) :
    signal t V = 2 * (e:ℂ) * t * F.2 := by
  rw [signal,contracted h (in_column m t),(flip_coefficients t).1,(flip_coefficients t).2]
  have hh := ofReal_ne_zero.mpr hm.ne'
  push_cast
  field_simp
  ring_nf
  simp [I_sq]

theorem dirac (h : IsFormFactorPair e m (outgoing m t) (incoming m t) V F) :
    read t (otherSpin t) V = 2 * (e:ℂ) * F.1 := by
  rw [contracted h (other_column m t),(other_coefficients t).1,(other_coefficients t).2]
  ring

end
end QED.PowerCounting.SpinFlip
end
