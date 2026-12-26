/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact counterterm obligations after removal of the prescription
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

/-- Two scalar functions for the electron self-energy on the shrunken neighborhood.
The derivative is still part of the obligation. -/
def MassIdentity (P : Params) (E : Ct) (s a : ℝ) : Prop :=
  ∃ r > 0, r ≤ collar P ∧ ∃ A B : ℝ → ℂ,
    (∀ p : Vec, -(P.m + r)^2 < dot p p →
      self0 P E 3 p = A (dot p p) • Dirac.slash p + (B (dot p p) * P.m) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    A (-P.m^2) * ((-P.m : ℝ) : ℂ) + B (-P.m^2) * P.m = s ∧
    HasDerivAt (shellFun A B P.m) (a:ℂ) (-P.m)

def ChargeIdentity (P : Params) (E : Ct) (c : ℝ) : Prop :=
  ∀ p : Vec, dot p p = -P.m^2 → 0 < p 0 → ∀ (μ : Fin 4) (u w : Fin 4 → ℂ),
    Dirac.slash p *ᵥ u = -((P.m : ℂ) • u) → w ᵥ* Dirac.slash p = -((P.m : ℂ) • w) →
    w ⬝ᵥ (charge0 P E 3 p μ *ᵥ u) = (c:ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u))

def LightIdentity (P : Params) (E : Ct) (b : ℝ) : Prop :=
  ∀ p : Vec, dot p p = 0 → ∀ μ ν, vacuum0 P E 3 p μ ν = ((b * (p μ * p ν) : ℝ) : ℂ)

def Identities (P : Params) (D : Ct) (s a c b : ℝ) : Prop :=
  MassIdentity P (cleared D 2) s a ∧ ChargeIdentity P (cleared D 2) c ∧ LightIdentity P (cleared D 2) b

theorem broaden (hp : Regulated P) {r R : ℝ} (hr : 0 < r) (hl : r ≤ R)
    (h : -(P.m+r)^2 < dot p p) : -(P.m+R)^2 < dot p p :=
  lt_of_le_of_lt (neg_le_neg (pow_le_pow_left₀ (add_pos hp.hm hr).le
    (add_le_add_right hl P.m) _)) h

theorem mass_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    SelfData P (OrderNine.flavors P) D 3 electron s a ↔ MassIdentity P D s a := by
  constructor
  · rintro ⟨r,hr,A,B,h,hs,ha⟩
    have hx := lt_min hr (collar_pos hp)
    refine ⟨_,hx,min_le_right _ _,A,B,?_,hs,ha⟩
    intro p hh
    apply Matrix.ext
    intro i j
    exact tendsto_nhds_unique (self_limit hp hd (k:=3) (by decide)
      (broaden hp hx (min_le_right _ _) hh) i j) (h p (broaden hp hx (min_le_left _ _) hh) i j)
  · rintro ⟨r,hr,hl,A,B,h,hs,ha⟩
    refine ⟨r,hr,A,B,?_,hs,ha⟩
    intro p hh i j
    have ht := self_limit hp hd (k:=3) (by decide) (broaden hp hr hl hh) i j
    rw [h p hh] at ht
    exact ht

theorem charge_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    ChargeData P (OrderNine.flavors P) D 3 electron c ↔ ChargeIdentity P D c := by
  constructor
  · intro h p hh ht μ u w hu hw
    exact tendsto_nhds_unique (charge_sandwich hp hd (k:=3) (by decide) hh ht μ u w)
      (h p hh ht μ u w hu hw)
  · intro h p hh ht μ u w hu hw
    rw [← h p hh ht μ u w hu hw]
    exact charge_sandwich hp hd (by decide) hh ht μ u w

theorem light_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    PhotonData P (OrderNine.flavors P) (cleared D 2) 3 b ↔ LightIdentity P (cleared D 2) b := by
  have hk (p : Vec) (h : dot p p = 0) : -(lightRadius P)^2 < dot p p := by
    rw [h]
    exact neg_neg_of_pos (sq_pos_of_pos (radius_pos hp))
  constructor
  · intro h p hh μ ν
    exact tendsto_nhds_unique (vacuum_limit hp hd (k:=3) le_rfl (hk p hh) μ ν) (h p hh μ ν)
  · intro h p hh μ ν
    rw [← h p hh μ ν]
    exact vacuum_limit hp hd le_rfl (hk p hh) μ ν

theorem sources_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    Sources P D s a c b ↔ Identities P D s a c b :=
  and_congr (mass_iff hp (clear_lower hd))
    (and_congr (charge_iff hp (clear_lower hd)) (light_iff hp hd))

theorem exists_iff (hp : Regulated P) (hd : OrderNine.lower P D) :
    (∃ E, through P E) ↔ ∃ s a c b, Identities P D s a c b := by
  simp only [through_iff_sources hp hd, sources_iff hp hd]

end
end QED.PowerCounting
end
