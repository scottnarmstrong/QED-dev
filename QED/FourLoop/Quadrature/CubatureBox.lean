/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CubatureFringe
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact polynomial moments on half-open positive boxes
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MeasureTheory QFT.Slopes
namespace QFT.Cubature
noncomputable section

variable {n k r d e : ℕ} {x y : Point n} {g : Point n → ℝ} {f : Point n → ℂ}
variable {B a C : ℝ} {p q : Terms n}

def read (p : Terms n) (x : Point n) := MvPolynomial.eval (castW (aug x)) p

structure Box (n : ℕ) where
  lo : Point n
  hi : Point n
  pos : lo ∈ orthant n
  order : lo ≤ hi

namespace Box
variable (S : Box n)

def region : Set (Point n) := univ.pi fun i => Ioc (S.lo i) (S.hi i)

theorem mem : x ∈ S.region ↔ ∀ i, S.lo i < x i ∧ x i ≤ S.hi i := by
  simp [region]

theorem measurable : MeasurableSet S.region :=
  (measurableSet_pi (countable_univ (α:=Fin n))).mpr (.inl fun _ _ => measurableSet_Ioc)

theorem inside : S.region ⊆ orthant n := fun _ h i => (S.pos i).trans ((S.mem.mp h) i).1

theorem bounds (hx : x ∈ S.region) : S.lo ≤ x ∧ x ≤ S.hi :=
  ⟨fun i => ((S.mem.mp hx) i).1.le,fun i => ((S.mem.mp hx) i).2⟩

theorem top : S.hi ∈ orthant n := fun i => lt_of_lt_of_le (S.pos i) (S.order i)

theorem integrable (p : Terms n) : IntegrableOn (read p) S.region := by
  have h : Continuous (fun x : Point n => castW (aug x)) := by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simp [castW,aug_last,continuous_const]
    | cast i => simp only [castW,aug_first]; fun_prop
  have hc : Continuous (read p) := (MvPolynomial.continuous_eval p).comp h
  exact hc.integrableOn_Icc.mono_set (fun _ hy => S.bounds hy)

def unitMoment (a b : ℝ) (r : ℕ) : ℝ := (b^(r+1) - a^(r+1)) / (r+1:ℝ)
def moment (j : Fin (n+1) →₀ ℕ) :=
  ∏ i : Fin n, unitMoment (S.lo i) (S.hi i) (j i.castSucc)

def value (p : Terms n) : ℂ := ∑ j ∈ p.support, p.coeff j * (S.moment j : ℂ)

theorem monomial (j : Fin (n+1) →₀ ℕ) (c : ℂ) :
    (∫ x in S.region, read (MvPolynomial.monomial j c) x) = c * (S.moment j : ℂ) := by
  have he (x : Point n) :
      read (MvPolynomial.monomial j c) x = c * ((∏ i : Fin n, x i ^ j i.castSucc : ℝ) : ℂ) := by
    rw [read,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_castSucc]
    simp only [castW,aug_last,aug_first,Complex.ofReal_one,one_pow,mul_one,
      Complex.ofReal_prod,Complex.ofReal_pow]
  simp only [he,integral_const_mul,integral_complex_ofReal]
  rw [region,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i : Fin n => fun t : ℝ => t ^ j i.castSucc)]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_of_le (S.order i),integral_pow]
  rfl

theorem exact (p : Terms n) : (∫ x in S.region, read p x) = S.value p := by
  have he (x : Point n) :
      read p x = ∑ j ∈ p.support, read (MvPolynomial.monomial j (p.coeff j)) x := by
    unfold read
    rw [← MvPolynomial.eval_sum,← MvPolynomial.as_sum p]
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => S.integrable _)]
  exact Finset.sum_congr rfl (fun _ _ => S.monomial _ _)

end Box

end
end QFT.Cubature
end
