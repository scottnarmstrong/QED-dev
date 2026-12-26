/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.PowerSimplex

/-!
# The derivative is diagonal times a rank-one update
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}
open Matrix
open QED.Integration.TwoLoop (simplexPoint_castSucc simplexPoint_last)
variable {k : ℕ} {x : Point n}

def grad (k : ℕ) (x : Point n) : Point n :=
  fun i => ((1-∑ j, x j)^(k-1) - x i^(k-1)) / scale k x

def matrix (k : ℕ) (x : Point n) : Matrix (Fin n) (Fin n) ℝ :=
  ((k : ℝ) / scale k x) • (diagonal (fun i => x i^(k-1)) *
    (1 + replicateCol Unit x * replicateRow Unit (grad k x)))

def deriv (k : ℕ) (x : Point n) : Point n →L[ℝ] Point n :=
  (matrix k x).toLin'.toContinuousLinearMap

theorem matrix_apply (k : ℕ) (x v : Point n) (i : Fin n) :
    deriv k x v i = k / scale k x * (x i ^ (k-1) * (v i + x i *
      (((1-∑ j, x j)^(k-1) * ∑ j, v j - ∑ j, x j^(k-1) * v j) / scale k x))) := by
  change ((matrix k x).toLin' v) i = _
  rw [toLin'_apply,matrix,smul_mulVec,← mulVec_mulVec,add_mulVec,one_mulVec,
    Pi.smul_apply,smul_eq_mul,mulVec_diagonal,Pi.add_apply,← mulVec_mulVec]
  have hu (w : Point n) : (replicateCol Unit w *ᵥ replicateRow Unit (grad k x) *ᵥ v) i =
      w i * ∑ j, grad k x j * v j := by
    simp [mulVec,dotProduct]
  rw [hu]
  simp only [grad,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,Finset.sum_sub_distrib,
    ← Finset.mul_sum]

theorem expanded (k : ℕ) (x : Point n) :
    scale k x = ∑ j, x j ^ k + (1-∑ j, x j)^k := by
  simp only [scale,Real.rpow_natCast,Fin.sum_univ_castSucc,simplexPoint_castSucc,simplexPoint_last]

theorem derivative (hk : 0 < k) (hx : x ∈ inside n) :
    HasFDerivAt (move k) (deriv k x) x := by
  have hp (i : Fin n) := hasFDerivAt_apply (𝕜:=ℝ) i x
  have ha := HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hp i)
  have hb := ((hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fun_sub ha).pow k
  have hh := (HasFDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (hp i).pow k)).fun_add hb
  simp_rw [← expanded] at hh
  have hr := (hasDerivAt_inv (scale_pos k hx).ne').comp_hasFDerivAt x hh
  refine hasFDerivAt_pi'.mpr fun i => ?_
  have hc := ((hp i).pow k).fun_mul hr
  simp only [move,liftP,Real.rpow_natCast,div_eq_mul_inv]
  simp only [Function.comp_def] at hc
  convert hc using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    _root_.add_apply,_root_.smul_apply,_root_.sub_apply,
    _root_.zero_apply,_root_.sum_apply,smul_eq_mul,nsmul_eq_mul,
    matrix_apply]
  simp only [mul_assoc,← Finset.mul_sum]
  rw [show x i ^ k = x i ^ (k-1) * x i by
    rw [← pow_succ,Nat.sub_add_cancel hk]]
  ring

end
end QFT.PowerSimplex
end
