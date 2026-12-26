/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendWindow
public import QED.Algebra.SandwichReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four matrix equalities replace the unrestricted external spinor tests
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

abbrev M4 := Matrix (Fin 4) (Fin 4) ℂ
def massProj (m : ℝ) (p : Vec) : M4 := (m:ℂ) • (1 : M4) - slash p
def sameSpin (m : ℝ) (p' p : Vec) (X Y : M4) : Prop :=
  massProj m p' * X * massProj m p = massProj m p' * Y * massProj m p

theorem sameSpin_iff (hm : 0 < m) (ho : dot p' p' = -m^2) (hi : dot p p = -m^2)
    {X Y : M4} :
    sameSpin m p' p X Y ↔ ∀ u w : Fin 4 → ℂ,
      slash p *ᵥ u = -((m:ℂ) • u) → w ᵥ* slash p' = -((m:ℂ) • w) →
      w ⬝ᵥ (X *ᵥ u) = w ⬝ᵥ (Y *ᵥ u) :=
  ⟨fun h _ _ hu hw => sandwich_eq_of_mul_mul_eq hm.ne' h hu hw,
    mass_sub_slash_mul_mul_eq_of_sandwich ho hi⟩

def fit (P : Params) (p' p : Vec) (F : ℂ × ℂ) : Vertex := fun μ =>
  (P.e:ℂ) • (F.1 • gamma μ - (I / (P.m:ℂ) * F.2) •
    ∑ ν, ((Minkowski.lower (p'-p) ν : ℝ):ℂ) • lorentzGen μ ν)

def fits (P : Params) (p' p : Vec) (V : Vertex) :=
  ∀ μ, sameSpin P.m p' p (V μ) (fit P p' p (pair0 P p' p V) μ)

theorem fits_iff (hp : Regulated P) (ho : dot p' p' = -P.m^2) (hi : dot p p = -P.m^2)
    {V : Vertex} :
    fits P p' p V ↔ IsFormFactorPair P.e P.m p' p V (pair0 P p' p V) := by
  simp only [fits,sameSpin_iff hp.hm ho hi,fit,smul_mulVec,dotProduct_smul,smul_eq_mul,
    IsFormFactorPair]

def ChargeCheck (m : ℝ) (F : Vec → Vertex) (c : ℝ) : Prop :=
  ∀ p, dot p p = -m^2 → 0 < p 0 → ∀ μ, sameSpin m p p (F p μ) ((c:ℂ) • gamma μ)

theorem charge_check (hm : 0 < m) {F : Vec → Vertex} :
    ChargeCheck m F c ↔ ∀ p : Vec, dot p p = -m^2 → 0 < p 0 → ∀ (μ : Fin 4) (u w : Fin 4 → ℂ),
      slash p *ᵥ u = -((m:ℂ) • u) → w ᵥ* slash p = -((m:ℂ) • w) →
      w ⬝ᵥ (F p μ *ᵥ u) = (c:ℂ) * (w ⬝ᵥ (gamma μ *ᵥ u)) := by
  unfold ChargeCheck
  apply forall_congr'
  intro p
  apply forall_congr'
  intro h
  simp only [sameSpin_iff hm h h,smul_mulVec,dotProduct_smul,smul_eq_mul]

end
end QED.PowerCounting
end
