/-
Released under Apache 2.0.
-/
module

public import QED.ChainProof.RepsIntBBComplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The rest matrix element of the electron line

For an electron at rest with energy `w` and a transverse photon line `K η - k k`, the trace of the
electron line against `(1 + γ⁰)/4` is `N/den`, where
`N = -3 m K + K w + 3 K k⁰ - 2 w (k⁰)²` and `den` is the denominator of the inner electron. The line
with a second `γ⁰` between two equal propagators is the derivative in `w`.
-/

@[expose] public section
open Complex Matrix QED.Dirac QED.ChainProof.RepsIntBB
namespace QED.FourLoop.Shares
noncomputable section

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ

/-- The momentum of an electron at rest with energy `w`. -/
def still (w : ℝ) : Fin 4 → ℝ := ![w,0,0,0]

/-- `K η - k k` with lower indices. -/
def lowT (k : Fin 4 → ℂ) (b : Fin 4 × Fin 4) : ℂ :=
  Minkowski.metric b.1 b.2 * dotC k k -
    (Minkowski.metric b.1 b.1 * k b.1) * (Minkowski.metric b.2 b.2 * k b.2)

/-- The electron line closed with the transverse photon line. -/
def closed (k : Fin 4 → ℂ) (X : Mat4) : Mat4 :=
  ∑ b : Fin 4 × Fin 4, lowT k b • (gamma b.2 * X * gamma b.1)

/-- The rest matrix element. -/
def restOf (X : Mat4) : ℂ := trace (X * (1+gamma 0)) / 4

theorem closed_smul (k : Fin 4 → ℂ) (c : ℂ) (X : Mat4) : closed k (c • X) = c • closed k X := by
  simp only [closed,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _

theorem closed_add (k : Fin 4 → ℂ) (X Y : Mat4) : closed k (X+Y) = closed k X+closed k Y := by
  simp only [closed,Matrix.mul_add,Matrix.add_mul,smul_add,Finset.sum_add_distrib]

theorem rest_smul (c : ℂ) (X : Mat4) : restOf (c • X) = c * restOf X := by
  simp only [restOf,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc]

theorem rest_add (X Y : Mat4) : restOf (X+Y) = restOf X+restOf Y := by
  simp only [restOf,Matrix.add_mul,trace_add,add_div]

theorem one_lit : (1 : Mat4) = !![1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem num_lit (m : ℝ) (s : Fin 4 → ℂ) : numC m s =
    !![(m:ℂ),0,s 0-s 3,-(s 1)+s 2*I;0,m,-(s 1)-s 2*I,s 0+s 3;
      s 0+s 3,s 1-s 2*I,m,0;s 1+s 2*I,s 0-s 3,0,m] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numC,slashC,Fin.sum_univ_four,gamma,Minkowski.metric] <;> ring

theorem closed_num (k : Fin 4 → ℂ) (m w : ℝ) :
    restOf (closed k (numC m (cv (still w)+k))) =
      -3*m*dotC k k+dotC k k*w+3*dotC k k*k 0-2*w*k 0^2 := by
  rw [num_lit]
  simp [restOf,closed,lowT,Fintype.sum_prod_type,trace,Fin.sum_univ_four,one_lit,
    gamma,Minkowski.metric,cv,still,dotC]
  ring_nf
  simp only [I_sq]
  ring

theorem closed_gamma (k : Fin 4 → ℂ) :
    restOf (closed k (gamma 0)) = dotC k k-2*k 0^2 := by
  simp [restOf,closed,lowT,Fintype.sum_prod_type,trace,Fin.sum_univ_four,one_lit,
    gamma,Minkowski.metric,dotC]
  ring

theorem num_square (m : ℝ) (s : Fin 4 → ℂ) :
    numC m s * gamma 0 * numC m s = denC m 0 s • gamma 0 + (2*s 0) • numC m s := by
  rw [num_lit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [denC,Matrix.mul_apply,Fin.sum_univ_four,gamma,Minkowski.metric,dotC] <;>
    first | ring1 | (ring_nf; simp only [I_sq]; ring)

theorem den_still (m w : ℝ) (k : Fin 4 → ℂ) :
    denC m 0 (cv (still w)+k) = dotC k k+m^2-w^2-2*w*k 0 := by
  simp [denC,dotC,Fin.sum_univ_four,Minkowski.metric,cv,still]
  ring

/-- **The electron line at rest.** -/
theorem closed_line (k : Fin 4 → ℂ) (m w : ℝ) :
    restOf (closed k (epC m 0 (cv (still w)+k))) =
      (-3*m*dotC k k+dotC k k*w+3*dotC k k*k 0-2*w*k 0^2)/(dotC k k+m^2-w^2-2*w*k 0) := by
  rw [epC,closed_smul,rest_smul,closed_num,den_still,inv_mul_eq_div]

/-- **The electron line at rest with a `γ⁰` at zero transfer.** -/
theorem closed_vertex (k : Fin 4 → ℂ) (m w : ℝ) :
    restOf (closed k (epC m 0 (cv (still w)+k) * gamma 0 * epC m 0 (cv (still w)+k))) =
      (dotC k k-2*k 0^2)/(dotC k k+m^2-w^2-2*w*k 0)+
        (-3*m*dotC k k+dotC k k*w+3*dotC k k*k 0-2*w*k 0^2)*(2*w+2*k 0)/
          (dotC k k+m^2-w^2-2*w*k 0)^2 := by
  have h0 : (cv (still w)+k) 0 = w+k 0 := by simp [cv,still]
  rw [epC,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,num_square,closed_smul,closed_smul,
    closed_add,closed_smul,closed_smul,rest_smul,rest_smul,rest_add,rest_smul,rest_smul,closed_num,
    closed_gamma,h0]
  rw [den_still]
  field_simp

end
end QED.FourLoop.Shares
end
