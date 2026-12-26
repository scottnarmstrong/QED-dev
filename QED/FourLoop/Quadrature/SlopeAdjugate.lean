/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeSymanzik
public import QED.Integration.LoopParamNumerator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree bounds for covariance and affine shifts
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open QED.ChainProof.SetDWard QED.Integration.LoopParam Matrix
namespace QFT.Slopes
noncomputable section

variable {n L : ℕ}

def A (a : Rows n L) (x : Point n) := symanzikMatrix a (simplexPoint x)

variable (a : Rows n L)

theorem entry (i j : Fin L) : RForm 1 (fun x => A a x i j) := by
  simp only [RForm,A,symanzikMatrix,Matrix.of_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  exact Form.sum _ fun k _ => ((Form.coord k).right _).right _

theorem coeff (q : Weights n) (i : Fin L) :
    RForm 1 (fun x => coefVec a (simplexPoint x) q i) := by
  simp only [RForm,coefVec,Complex.ofReal_sum,Complex.ofReal_mul]
  exact Form.sum _ fun k _ => ((Form.coord k).right _).right _

theorem adj (i j : Fin L) :
    RForm (L-1) (fun x => (A a x).adjugate i j) := by
  simp only [RForm,Matrix.adjugate_apply,Matrix.det_apply',Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_prod]
  apply Form.sum
  intro σ _
  apply Form.left
  let k := fun t => if t = j then 0 else 1
  have he : (∑ r, k (σ r)) = L-1 := by
    rw [Equiv.sum_comp σ k]
    rw [←Finset.sum_erase_add _ k (Finset.mem_univ j)]
    have h : ∑ i ∈ Finset.univ.erase j, k i = ∑ _ ∈ Finset.univ.erase j, 1 :=
      Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
    rw [h]
    simp [k]
  rw [←he]
  apply Form.prod
  intro t _
  by_cases ht : σ t = j
  · simp only [k,ht,↓reduceIte,Matrix.updateRow_self]
    exact Form.const _
  · simp only [k,ht,↓reduceIte,Matrix.updateRow_ne ht]
    exact entry a _ _

theorem cof (hu : ∀ x ∈ inside n, 0 < u a x) (i j : Fin L) :
    RForm (L-1) (fun x => (A a x)⁻¹ i j * u a x) := by
  refine (Form.congr (adj a i j) fun x hx => ?_)
  dsimp only
  rw [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  have hp : (A a x).det ≠ 0 := (hu _ hx).ne'
  change _ = (((A a x).det⁻¹ * (A a x).adjugate i j * (A a x).det : ℝ) : ℂ)
  field_simp

theorem solve (hu : ∀ x ∈ inside n, 0 < u a x) (q : Weights n) (i : Fin L) :
    RForm L (fun x => ((A a x)⁻¹ *ᵥ coefVec a (simplexPoint x) q) i * u a x) := by
  have he : L-1+1=L := by have := i.isLt; omega
  have h := Form.sum Finset.univ (fun j _ => Form.mul (cof a hu i j) (coeff a q j))
  rw [he] at h
  refine h.congr ?_
  intro x _
  simp only [mulVec,dotProduct,Finset.sum_mul,Complex.ofReal_mul,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem translated (hu : ∀ x ∈ inside n, 0 < u a x) (q : External n)
    (i : Fin L × Fin 4) :
    Numerator L (u a) (fun x => (loopParamShift a q x i.1 i.2 : ℂ)) := by
  have hh (j) := solve a hu (fun m => q m j) i.1
  rcases i with ⟨i,j⟩
  induction j using Fin.cases with
  | zero => simpa only [Numerator,loopParamShift,loopMomenta,Fin.cons_zero,energyShift,A,
      RForm,Complex.ofReal_mul] using hh 0
  | succ j => simpa only [Numerator,loopParamShift,loopMomenta,Fin.cons_succ,spatialShift,A,
      RForm,Complex.ofReal_mul] using hh j.succ

end
end QFT.Slopes
end
