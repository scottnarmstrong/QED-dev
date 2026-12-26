/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendSpin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting the invariant self-energy without division by p²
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
open QED.GradedProof QED.GradedProof.GEx2
open QED.Dirac QED.OneLoop
variable {m r : ℝ}

/-- A real affine section of `p ↦ p²`, also at the null cone. -/
def axis (x : ℝ) : Vec := ![(1-x)/2,(1+x)/2,0,0]
def ray : Vec := ![1,-1,0,0]

theorem axis_sq (x : ℝ) : dot (axis x) (axis x) = x := by
  simp [axis,dot_eq]
  ring

theorem ray_axis (x : ℝ) : dot ray (axis x) = -1 := by
  simp [axis,ray,dot_eq]
  ring

theorem ray_sq : dot ray ray = 0 := by norm_num [ray,dot_eq]

def coeffA (F : Vec → M4) (x : ℝ) := trace (slash ray * F (axis x))/4
def coeffB (m : ℝ) (F : Vec → M4) (x : ℝ) := trace (F (axis x))/(4*m)

def form (m : ℝ) (A B : ℝ → ℂ) (p : Vec) : M4 :=
  A (dot p p) • slash p + (B (dot p p) * m) • (1 : M4)

theorem read_coeffs (hm : 0 < m) {F : Vec → M4} {A B : ℝ → ℂ} {x : ℝ}
    (h : F (axis x) = form m A B (axis x)) :
    coeffA F x = A x ∧ coeffB m F x = B x := by
  have hM : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [coeffA,coeffB,h,form,axis_sq,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    trace_add,trace_smul,trace_one,trace_slash,trace_slash_mul_slash,ray_axis,
    smul_eq_mul,Fintype.card_fin]
  push_cast
  constructor
  · ring
  · field_simp
    ring

def scalar (m : ℝ) (F : Vec → M4) := shellFun (coeffA F) (coeffB m F) m
def MassCheck (m ρ : ℝ) (F : Vec → M4) (s a : ℝ) : Prop :=
  (∃ r > 0, r ≤ ρ ∧ ∀ p : Vec, -(m+r)^2 < dot p p →
    F p = form m (coeffA F) (coeffB m F) p) ∧
  scalar m F (-m) = s ∧ HasDerivAt (scalar m F) (a:ℂ) (-m)

theorem recover_mass (hm : 0 < m) {ρ : ℝ} {F : Vec → M4} (hr : 0 < r) (hl : r ≤ ρ)
    {A B : ℝ → ℂ} (hf : ∀ p : Vec, -(m+r)^2 < dot p p → F p = form m A B p)
    (hs : A (-m^2) * ((-m:ℝ):ℂ) + B (-m^2) * m = s)
    (ha : HasDerivAt (shellFun A B m) (a:ℂ) (-m)) : MassCheck m ρ F s a := by
  have he (x : ℝ) (hx : -(m+r)^2 < x) : coeffA F x = A x ∧ coeffB m F x = B x :=
    read_coeffs hm (hf _ (by rwa [axis_sq]))
  have hz : -(m+r)^2 < -m^2 := by nlinarith
  refine ⟨⟨r,hr,hl,?_⟩,?_,?_⟩
  · intro p hp
    rw [hf p hp]
    simp only [form,(he _ hp).1,(he _ hp).2]
  · simpa only [scalar,shellFun,neg_sq,(he _ hz).1,(he _ hz).2] using hs
  · apply ha.congr_of_eventuallyEq
    have hx : ∀ᶠ z : ℝ in 𝓝 (-m), -(m+r)^2 < -z^2 :=
      (continuousAt_const.eventually_lt (continuousAt_id.pow 2).neg (by simpa using hz))
    filter_upwards [hx] with z h
    simp only [scalar,shellFun,(he _ h).1,(he _ h).2]

theorem mass_check (hp : Regulated P) :
    MassIdentity P D s a ↔ MassCheck P.m (collar P) (self0 P D 3) s a := by
  constructor
  · rintro ⟨r,hr,hl,A,B,h,hs,ha⟩
    exact recover_mass hp.hm hr hl (A:=A) (B:=B) h hs ha
  · rintro ⟨⟨r,hr,hl,h⟩,hs,ha⟩
    exact ⟨r,hr,hl,_,_,h,by simpa only [scalar,shellFun,neg_sq] using hs,ha⟩

end
end QED.PowerCounting
end
