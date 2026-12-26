/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SameDispersion

/-!
# The exact nine flavour pairs and their common signed integral
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
variable {s t x : ℝ}

structure PV where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 1 ≤ a
  hb : 1 ≤ b
  charge : 1 + c + d = 0
  mass : 1 + c*a + d*b = 0

namespace PV

variable (R : PV)
def S : Fin 3 → ℝ := ![1,R.a,R.b]
def coeff : Fin 3 → ℝ := ![1,R.c,R.d]
theorem ge (i) : 1 ≤ R.S i := by
  fin_cases i
  · exact le_rfl
  · exact R.ha
  · exact R.hb

def pol (x : ℝ) := ∑ i, R.coeff i * bubble (R.S i) x
def spec (v : ℝ × ℝ) :=
  ∑ i, ∑ j, (R.coeff i * R.coeff j) * kernel (R.S i) (R.S j) v
def full := ∫ v, R.spec v ∂ν
def physical (x : ℝ) := setCLambda x * R.pol x ^ 2

theorem pol_eq (x : ℝ) :
    R.pol x = setCDeltaAlpha x + (R.c * bubble R.a x + R.d * bubble R.b x) := by
  simp [pol,coeff,S,bubble,Fin.sum_univ_succ,setCDeltaAlpha,setCKQ]

theorem integrable_spec : Integrable R.spec ν :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (kernel_int (R.ge i) (R.ge j)).const_mul _

theorem expanded (x : ℝ) : R.physical x =
    ∑ i, ∑ j, R.coeff i * R.coeff j * euclidean (R.S i) (R.S j) x := by
  rw [physical,sq,pol,Finset.sum_mul]
  simp only [Finset.mul_sum,euclidean]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem integrable_physical : Integrable R.physical μ := by
  simp only [funext R.expanded]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (product_int (R.ge i) (R.ge j)).const_mul _

theorem full_eq : R.full = ∫ x, R.physical x ∂μ := by
  have step (m : Measure (ℝ × ℝ)) (f : ℝ → ℝ → ℝ × ℝ → ℝ)
      (h : ∀ i j, Integrable (f (R.S i) (R.S j)) m) :
      (∫ x, (∑ i, ∑ j, R.coeff i * R.coeff j * f (R.S i) (R.S j) x) ∂m) =
        ∑ i, ∑ j, R.coeff i * R.coeff j * ∫ x, f (R.S i) (R.S j) x ∂m := by
    have hi (i j) := (h i j).const_mul (R.coeff i * R.coeff j)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    simp only [integral_const_mul]
  have hi (i j) := (product_int (R.ge i) (R.ge j)).const_mul (R.coeff i * R.coeff j)
  unfold full spec
  rw [step ν kernel (fun i j => kernel_int (R.ge i) (R.ge j)),funext R.expanded,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,← formula (R.ge i) (R.ge j)]
  rfl

end PV

end
end QED.ChainPilot.Same
end
