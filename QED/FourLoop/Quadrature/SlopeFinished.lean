/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.SlopeStein
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A homogeneous numerator of known degree for any admissible loop polynomial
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

variable (h : Regular a p M)

include h

theorem polynomial (q : External n) (d : ℕ) : proven a p M q d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hr P hp
    have hf (b) (hb : b ∈ P.support) :=
      mono_form h ih hr b ((le_totalDegree hb).trans hp) (P.coeff b)
    refine (MomentForm.sum P.support hf).congr ?_
    intro x hx
    have hb (e) (he : e ∈ P.support) :
        (trans (loopParamShift a q x) (monomial e (P.coeff e))).totalDegree + 4*L <
          2 * (2*L+r) := by
      have ha := ((trans_degree (loopParamShift a q x) _).trans
        ((totalDegree_monomial_le e (P.coeff e)).trans (le_totalDegree he))).trans hp
      omega
    simp only [moment]
    rw [←sdModel_wickIntegral_finsetSum_of_pos (h.pd _ hx) (h.pos _ hx) _ _ hb]
    rw [←map_sum,support_sum_monomial_coeff]

theorem exact_form (q : External n) (P : Poly L) (hd : P.totalDegree ≤ d)
    (hk : d + 4*L < 2 * (n+1)) :
    Numerator ((d+(n+1-2*L))*L) (den a p M d (n+1-2*L))
      (moment a p M q (n+1-2*L) P) :=
  polynomial h q d _ (by omega) _ hd

end
end QFT.Slopes
end
