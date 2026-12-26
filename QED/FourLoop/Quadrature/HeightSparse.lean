/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightAxis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total degree permits a sparse reconstruction from positive samples
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MvPolynomial Finset
namespace QFT.Slopes
noncomputable section

variable {n e : ℕ} {p : Terms n} {b : ℕ → ℂ}

abbrev Grid (n e : ℕ) := Fin (n+1) → Fin (e+1)
def active (n e : ℕ) : Finset (Grid n e) := univ.filter fun z => ∑ i, (z i).val ≤ e

def stock (b : ℕ → ℂ) (z : Grid n e) := fun i => b (z i)

def stencil (b : ℕ → ℂ) (s z : Grid n e) := ∏ i, incr b i (s i) (z i)

def response (b : ℕ → ℂ) (s : Grid n e) (j : Fin (n+1) →₀ ℕ) :=
  ∏ i, ∑ z : Fin (e+1), C (b z ^ j i) * incr b i (s i) z

theorem vanish (hb : Function.Injective b) (s : Grid n e) (j : Fin (n+1) →₀ ℕ)
    (hj : ∑ i, j i ≤ e) (h : response b s j ≠ 0) : ∑ i, (s i).val ≤ e := by
  apply le_trans _ hj
  apply sum_le_sum
  intro i _
  by_contra! hk
  exact h (prod_eq_zero (mem_univ i) (incr_low hb i (s i) hk))

theorem response_sum (hb : Function.Injective b) (j : Fin (n+1) →₀ ℕ)
    (hj : ∑ i, j i ≤ e) :
    ∑ s ∈ active n e, response b s j = j.prod (fun i k => X i^k) := by
  rw [active,sum_filter_of_ne fun s _ => vanish hb s j hj]
  unfold response
  rw [← Fintype.prod_sum (fun i (s : Fin (e+1)) =>
    ∑ z : Fin (e+1), C (b z ^ j i) * incr b i s z),j.prod_fintype _ (fun i => pow_zero _)]
  refine prod_congr rfl fun i _ => incr_spec hb i ?_
  exact (single_le_sum (f:=fun v => j v) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hj

theorem response_as_entries (b : ℕ → ℂ) (s : Grid n e) (j : Fin (n+1) →₀ ℕ) :
    response b s j = ∑ z, C (j.prod (fun i k => stock b z i ^ k)) * stencil b s z := by
  unfold response
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [prod_mul_distrib,j.prod_fintype _ (fun i => pow_zero _),map_prod]
  rfl

theorem entry_support (b : ℕ → ℂ) (s z : Grid n e) (hs : s ∈ active n e)
    (h : stencil b s z ≠ 0) : ∑ i, (z i).val ≤ e := by
  refine le_trans (sum_le_sum ?_) (mem_filter.mp hs).2
  intro i _
  by_contra! hk
  exact h (prod_eq_zero (mem_univ i) (incr_eq_zero i hk))

def kernel (b : ℕ → ℂ) (z : Grid n e) := ∑ s ∈ active n e, stencil b s z

def restore (b : ℕ → ℂ) (v : Grid n e → ℂ) :=
  ∑ z ∈ active n e, C (v z) * kernel b z

theorem restore_monomial (hb : Function.Injective b) (j : Fin (n+1) →₀ ℕ)
    (hj : ∑ i, j i ≤ e) (a : ℂ) :
    restore b (fun z : Grid n e => eval (stock b z) (monomial j a)) = monomial j a := by
  simp only [restore,eval_monomial,map_mul,kernel,mul_assoc,← mul_sum]
  rw [monomial_eq,← response_sum hb j hj]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [response_as_entries,active,sum_filter_of_ne]
  exact fun z _ h => entry_support b s z hs (right_ne_zero_of_mul h)

theorem recover (hb : Function.Injective b) (hp : p.totalDegree ≤ e) :
    restore b (fun z : Grid n e => eval (stock b z) p) = p := by
  rw [p.as_sum]
  simp only [restore,map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => restore_monomial hb j ?_ _
  have hm := le_totalDegree hj
  rw [j.sum_fintype _ (fun _ => rfl)] at hm
  exact hm.trans hp

end
end QFT.Slopes
end
