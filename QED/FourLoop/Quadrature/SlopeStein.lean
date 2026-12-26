/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control the degree through a missing or a paired coordinate
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open QED.ChainProof.SetDWard QED.Integration.LoopParam Matrix
open QED.Integration.LoopWick QED.ChainProof.SetDModel MvPolynomial MeasureTheory
namespace QFT.Slopes
noncomputable section

variable {n L d r : ℕ} {a : Rows n L} {p : External n} {M : Weights n} {q : External n}
variable {x : Point n} {f g : Point n → ℂ}

def proven (a : Rows n L) (p : External n) (M : Weights n) (q : External n) (d : ℕ) :=
  ∀ r, d < 2*r → ∀ P : Poly L, P.totalDegree ≤ d → MomentForm a p M d r (moment a p M q r P)

def paired (a : Rows n L) (p : External n) (M : Weights n) (q : External n)
    (r : ℕ) (P : Poly L) (i : Index L) (x : Point n) :=
  wickIntegral (A a x) (v a p M x:ℂ) (2*L+r-1)
    (wickCovDeriv (wickCovContraction (A a x) i) (trans (loopParamShift a q x) P))

variable (h : Regular a p M) (ih : ∀ t < d, proven a p M q t)
variable {P : Poly L} {i : Index L}

include h ih

theorem paired_form (hr : d < 2*r) (hp : P.totalDegree + 1 ≤ d) (i : Index L) :
    MomentForm a p M d r (paired a p M q r P i) := by
  rcases eq_or_ne P.totalDegree 0 with hz|hz
  · refine (MomentForm.zero a p M d r).congr fun x _ => ?_
    have he := (trans_degree (loopParamShift a q x) P).trans_eq hz
    rw [paired,wickCovDeriv_eq_zero_of_degree_zero _ _ (Nat.eq_zero_of_le_zero he)]
    simp [wickIntegral]
  have hd : 2 ≤ d := by omega
  have hv (j : Index L) : MomentForm a p M (d-2) (r-1) (moment a p M q (r-1) (pderiv j P)) :=
    ih (d-2) (by omega) (r-1) (by omega) _ ((loopWick_pderiv_totalDegree_le P j).trans (by omega))
  have ht := MomentForm.sum Finset.univ fun j _ => MomentForm.pair h (hv j) i j
  rw [Nat.sub_add_cancel hd,Nat.sub_add_cancel (show 1 ≤ r by omega)] at ht
  refine ht.congr fun x hx => ?_
  simp only [moment,paired]
  rw [wick_deriv (h.pd _ hx) (h.pos _ hx) _ _ _ (by omega),show 2*L+r-1=2*L+(r-1) by omega]

theorem monomial_step (hr : d < 2*r) (hp : P.totalDegree + 1 ≤ d) (i : Index L) :
    MomentForm a p M d r (moment a p M q r (P * X i)) := by
  have ha := paired_form h ih hr hp i
  have hb := ih (d-1) (by omega) r (by omega) P (by omega)
  have hc := MomentForm.shift h hb q i
  rw [Nat.sub_add_cancel (show 1 ≤ d by omega)] at hc
  refine MomentForm.congr (MomentForm.sub (MomentForm.left ha
    (1/(2*((↑(2*L+r:ℕ):ℂ)-1)))) hc) fun x hx => ?_
  exact (wick_split (h.pd _ hx) (h.pos _ hx) _ _ _ (by omega)).symm

theorem mono_form (hr : d < 2*r) (b : Index L →₀ ℕ) (hb : Finsupp.degree b ≤ d) (c : ℂ) :
    MomentForm a p M d r (moment a p M q r (monomial b c)) := by
  by_cases hz : b=0
  · subst b
    exact scalar h q d (by omega) c
  obtain ⟨i,hi⟩ := sdModel_exists_monomial_axis b hz
  let b' := b - Finsupp.single i 1
  have he : b' + Finsupp.single i 1 = b := Finsupp.sub_add_single_one_cancel hi
  have hh : Finsupp.degree b' + 1 = Finsupp.degree b := by
    simpa only [map_add,Finsupp.degree_single] using congrArg Finsupp.degree he
  have ht : (monomial b' c).totalDegree ≤ Finsupp.degree b' := totalDegree_monomial_le _ _
  have hk := congrArg (fun u => monomial u c) he
  rw [monomial_add_single,pow_one] at hk
  rw [← hk]
  exact monomial_step h ih hr (by omega) i

end
end QFT.Slopes
end
