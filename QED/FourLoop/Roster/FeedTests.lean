/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.FeedFunctions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear tests for the physical mass, residue, charge and polarization readings
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded QED.Numerical.Level
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
open QED.ChainProof.SetCLink QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration

namespace QED.OrderNine.Campaign.Source.Reduction
noncomputable section

open VertexReduction


variable {nf na N k l : ℕ} {κ : Fin N → Wick.VertexKind}
variable {C : Contraction nf na κ} {g : Grading κ}


open QED.GradedProof.GEx2 Matrix

structure Test (V W : Type) [Add V] [SMul ℝ V] [Add W] [SMul ℝ W] where
  holds : V → W → Prop
  add : ∀ {f g x y}, holds f x → holds g y → holds (f+g) (x+y)
  scale : ∀ (c : ℝ) {f x}, holds f x → holds (c • f) (c • x)

theorem Test.shift {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (t : Test V W)
    {v w : V} {x y : W} (h : t.holds w y) :
    t.holds (v+w) x ↔ t.holds v (x-y) := by
  constructor
  · intro hv
    simpa only [neg_one_smul,← sub_eq_add_neg,add_sub_cancel_right] using t.add hv (t.scale (-1) h)
  · intro hv
    simpa using t.add hv h

def S (m : ℝ) (F : Electron) (d : ℝ × ℝ) : Prop :=
  ∃ r > 0, ∃ A B : ℝ → ℂ,
    (∀ p : Momentum, -(m+r)^2 < Minkowski.dot p p → ∀ α β : Fin 4,
      Tendsto (fun ε => F ε p α β) (𝓝[>] 0)
        (𝓝 ((A (Minkowski.dot p p) • Dirac.slash p
          + (B (Minkowski.dot p p) * m) • (1 : Spin)) α β))) ∧
    A (-m^2) * ((-m:ℝ):ℂ) + B (-m^2) * m = d.1 ∧
    HasDerivAt (shellFun A B m) (d.2:ℂ) (-m)

def V (m : ℝ) (F : VertexAtZero) (c : ℝ) : Prop :=
  ∀ p : Momentum, Minkowski.dot p p = -m^2 → 0 < p 0 → ∀ (μ : Fin 4)
    (u w : Fin 4 → ℂ), Dirac.slash p *ᵥ u = -((m:ℂ) • u) →
    w ᵥ* Dirac.slash p = -((m:ℂ) • w) →
    Tendsto (fun ε => w ⬝ᵥ (F ε p μ *ᵥ u)) (𝓝[>] 0)
      (𝓝 ((c:ℂ) * (w ⬝ᵥ (Dirac.gamma μ *ᵥ u))))

def B (F : Photon) (b : ℝ) : Prop :=
  ∀ p : Momentum, Minkowski.dot p p = 0 → ∀ μ ν : Fin 4,
    Tendsto (fun ε => F ε p μ ν) (𝓝[>] 0) (𝓝 ((b * (p μ * p ν) : ℝ):ℂ))

def photon : Test Photon ℝ where
  holds := B
  add := by
    intro f g d e h k p hp μ ν
    simpa only [Pi.add_apply,add_mul,Complex.ofReal_add] using
      (h p hp μ ν).add (k p hp μ ν)
  scale := by
    intro c f d h p hp μ ν
    simpa only [Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,mul_assoc] using
      (h p hp μ ν).const_mul (c:ℂ)

def charge (m : ℝ) : Test VertexAtZero ℝ where
  holds := V m
  add := by
    intro f g d e h k p hp ht μ u w hu hw
    simpa only [Pi.add_apply,add_mul,Complex.ofReal_add,Matrix.add_mulVec,dotProduct_add] using
      (h p hp ht μ u w hu hw).add (k p hp ht μ u w hu hw)
  scale := by
    intro c f d h p hp ht μ u w hu hw
    simpa only [Pi.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,mul_assoc,
      Matrix.smul_mulVec,dotProduct_smul] using (h p hp ht μ u w hu hw).const_mul (c:ℂ)

end
end QED.OrderNine.Campaign.Source.Reduction
end
