/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeAdjugate
public import QED.ChainProof.SetDModelGaussian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A recursion for Gaussian moments of translated monomials
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open QED.ChainProof.SetDWard QED.Integration.LoopParam Matrix
open QED.Integration.LoopWick QED.ChainProof.SetDModel MvPolynomial MeasureTheory
namespace QFT.Slopes
noncomputable section

variable {n L d r : ℕ}

abbrev Index (L : ℕ) := Fin L × Fin 4
abbrev Poly (L : ℕ) := MvPolynomial (Index L) ℂ
abbrev Shift (L : ℕ) := Fin L → Fin 4 → ℝ

def slot (s : Shift L) (i : Index L) := (s i.1 i.2 : ℂ)

def trans (s : Shift L) : Poly L →+* Poly L :=
  eval₂Hom C (fun j => X j - C (slot s j))

theorem trans_degree (s : Shift L) (P : Poly L) : (trans s P).totalDegree ≤ P.totalDegree :=
  totalDegree_eval₂Hom_le_loopWick P _ fun j => (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X j)

theorem trans_C (s : Shift L) (c : ℂ) : trans s (C c) = C c := eval₂Hom_C _ _ _
theorem trans_X (s : Shift L) (i : Index L) : trans s (X i) = X i - C (slot s i) :=
  eval₂Hom_X' _ _ _

theorem trans_diff (s : Shift L) (P : Poly L) (i : Index L) :
    pderiv i (trans s P) = trans s (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [trans_C]
  | add P Q h k => simp only [map_add,h,k]
  | mul_X P j h =>
    simp only [map_mul,trans_X,Derivation.leibniz,smul_eq_mul,map_sub,pderiv_C,
      sub_zero,map_add,h,pderiv_X]
    by_cases e : j=i <;> simp [e]

theorem wick_sub {B : Matrix (Fin L) (Fin L) ℝ} {v : ℝ} (hB : B.PosDef) (hv : 0 < v)
    (P Q : Poly L) (hp : P.totalDegree + 4*L < 2*n) (hq : Q.totalDegree + 4*L < 2*n) :
    wickIntegral B (v:ℂ) n (P-Q) =
      wickIntegral B (v:ℂ) n P - wickIntegral B (v:ℂ) n Q := by
  have hi := sdModel_integrable_wick_of_slitPlane (n:=n) hB (Complex.ofReal_mem_slitPlane.mpr hv)
  simp only [wickIntegral,map_sub,sub_mul]
  exact integral_sub (hi _ hp) (hi _ hq)

theorem wick_split {B : Matrix (Fin L) (Fin L) ℝ} {v : ℝ} (hB : B.PosDef) (hv : 0 < v)
    (s : Shift L) (P : Poly L) (i : Index L) (hp : P.totalDegree + 4*L+1 < 2*n) :
    wickIntegral B (v:ℂ) n (trans s (P * X i)) =
      1 / (2*((n:ℂ)-1)) *
        wickIntegral B (v:ℂ) (n-1) (wickCovDeriv (wickCovContraction B i) (trans s P)) -
      slot s i * wickIntegral B (v:ℂ) n (trans s P) := by
  have ht := trans_degree s P
  have h₁ := totalDegree_mul (trans s P) (X i)
  have h₂ := totalDegree_mul (C (slot s i)) (trans s P)
  rw [totalDegree_X] at h₁
  rw [totalDegree_C] at h₂
  rw [map_mul,trans_X,mul_sub,mul_comm _ (C _),wick_sub hB hv _ _ (by omega) (by omega),
    wickIntegral_C_mul,sdModel_wickIntegral_mul_X_of_pos hB hv _ _ (by omega)]

theorem wick_deriv {B : Matrix (Fin L) (Fin L) ℝ} {v : ℝ} (hB : B.PosDef) (hv : 0 < v)
    (s : Shift L) (P : Poly L) (i : Index L) (hp : P.totalDegree - 1 + 4*L < 2*n) :
    wickIntegral B (v:ℂ) n (wickCovDeriv (wickCovContraction B i) (trans s P)) =
      ∑ j, wickCovContraction B i j * wickIntegral B (v:ℂ) n (trans s (pderiv j P)) := by
  rw [wickCovDeriv,sdModel_wickIntegral_finsetSum_of_pos hB hv _ _]
  · simp only [wickIntegral_C_mul,trans_diff]
  intro j _
  have h := totalDegree_mul (C (wickCovContraction B i j)) (pderiv j (trans s P))
  rw [totalDegree_C] at h
  have h₁ := loopWick_pderiv_totalDegree_le (trans s P) j
  have h₂ := trans_degree s P
  omega

end
end QFT.Slopes
end
