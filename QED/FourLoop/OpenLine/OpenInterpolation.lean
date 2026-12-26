/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenSmooth

/-!
# Exact one-dimensional sampling along the symmetric transfer
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)

open QED.TwoLoop.Bridge (IsLoopPoly IsLoopPolyMat)
open QED.GradedProof.X1D
open QED.TwoLoop.PauliZeroLimit (node lbasis node_injOn)

open _root_.Polynomial

def path (m : ℝ) (a : Fin 3) (s : ℝ) : PairArgs :=
  pairY (restMomentum m + (s/2) • axis a) (restMomentum m - (s/2) • axis a)

theorem path_zero (m : ℝ) (a : Fin 3) : path m a 0 = pairY (restMomentum m) (restMomentum m) := by
  simp [path]

def slope (a : Fin 3) (k : Fin 2 × Fin 4) : ℝ :=
  (if k.1 = 0 then 1 else -1) * axis a k.2 / 2

def affine (m : ℝ) (a : Fin 3) (k : Fin 2 × Fin 4) : ℂ[X] :=
  C (restMomentum m k.2 : ℂ) + C (slope a k : ℂ) * X

theorem affine_eq (m : ℝ) (a : Fin 3) (k : Fin 2 × Fin 4) (s : ℝ) :
    (affine m a k).eval (s:ℂ) = (path m a s k.1 k.2 : ℂ) := by
  rcases k with ⟨i,j⟩
  fin_cases i <;> simp [affine,path,slope,pairY] <;> ring

theorem affine_deg (m : ℝ) (a : Fin 3) (k : Fin 2 × Fin 4) : (affine m a k).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

theorem restrict {d : ℕ} {f : PairArgs → ℂ} (h : IsLoopPoly 2 d f) (m : ℝ) (a : Fin 3) :
    ∃ R : ℂ[X], R.natDegree ≤ d ∧ ∀ s : ℝ, R.eval (s:ℂ) = f (path m a s) := by
  obtain ⟨Q,hQ,hf⟩ := h
  refine ⟨∑ v ∈ Q.support, C (Q.coeff v) * ∏ k, (affine m a k)^(v k),?_,?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun v hv => (natDegree_C_mul_le _ _).trans <|
      (natDegree_prod_le _ _).trans ?_
    have he := (MvPolynomial.le_totalDegree hv).trans hQ
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) he
    exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (v k) (affine_deg m a k))
  · intro s
    simp only [hf,MvPolynomial.eval_eq',eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,affine_eq]

def sample (d : ℕ) (r : Fin (d+1)) (s : ℝ) := (lbasis d r).eval (s:ℂ)
def coeff (d : ℕ) (r : Fin (d+1)) := (derivative (lbasis d r)).eval 0

theorem sample_deriv (d : ℕ) (r : Fin (d+1)) : HasDerivAt (sample d r) (coeff d r) 0 := by
  have h := ((lbasis d r).hasDerivAt ((0:ℝ):ℂ)).comp_ofReal (z:=0)
  rw [Complex.ofReal_zero] at h
  exact h

theorem interpolate {d : ℕ} {f : PairArgs → ℂ} (h : IsLoopPoly 2 d f) (m : ℝ) (a : Fin 3)
    (s : ℝ) :
    f (path m a s) = ∑ r, sample d r s * f (path m a (PauliZeroLimit.node d r)) := by
  obtain ⟨R,hd,he⟩ := restrict h m a
  have hdeg : R.degree < (Finset.univ : Finset (Fin (d+1))).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd))
  have H := Lagrange.eq_interpolate_of_eval_eq (s:=Finset.univ)
    (v:=fun r : Fin (d+1) => (PauliZeroLimit.node d r:ℂ)) (r:=fun r => f (path m a (PauliZeroLimit.node d r)))
    (node_injOn d) hdeg (fun r _ => he _)
  rw [← he,H,Lagrange.interpolate_apply,eval_finsetSum]
  exact Finset.sum_congr rfl fun r _ => by rw [eval_mul,eval_C,mul_comm]; rfl

theorem stationary {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (he : ∀ s, f (-s) = f s) :
    HasDerivAt f 0 0 := by
  have hu := deriv_comp_neg f 0
  rw [show (fun x => f (-x)) = f from funext he,neg_zero] at hu
  have hz : deriv f 0 = 0 := by linear_combination hu / 2
  simpa only [hz] using hf.hasDerivAt

end Shell

end
end QED.OpenCatalogue.Routing
end
