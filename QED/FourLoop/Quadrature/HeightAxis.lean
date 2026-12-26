/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightExplicit
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested one-coordinate interpolation rules with exact polynomial increments
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open MvPolynomial Finset
namespace QFT.Slopes
noncomputable section

variable {n e : ℕ} {p : Terms n} {b : ℕ → ℂ}

def liftAt (i : Fin (n+1)) : Polynomial ℂ →+* Terms n :=
  Polynomial.eval₂RingHom C (X i)

def axis (b : ℕ → ℂ) (i : Fin (n+1)) (s z : ℕ) : Terms n :=
  if z < s then liftAt i (Lagrange.basis (range s) b z) else 0

def incr (b : ℕ → ℂ) (i : Fin (n+1)) (s z : ℕ) := axis b i (s+1) z - axis b i s z

theorem axis_spec (hb : Function.Injective b) (i : Fin (n+1))
    {k s : ℕ} (hk : k < s) (hs : s ≤ e+1) :
    ∑ z : Fin (e+1), C (b z ^ k) * axis b i s z = X i^k := by
  have hh : (Polynomial.X^k : Polynomial ℂ).degree < ((range s).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow,card_range]
    exact_mod_cast hk
  have he := congrArg (liftAt i) (Lagrange.eq_interpolate (v:=b) hb.injOn hh)
  have hX : liftAt i Polynomial.X = X i := Polynomial.eval₂_X _ _
  have hC (a : ℂ) : liftAt i (Polynomial.C a) = C a := Polynomial.eval₂_C _ _
  simp only [map_pow,hX,Lagrange.interpolate_apply,map_sum,map_mul,hC,Polynomial.eval_pow,
    Polynomial.eval_X] at he
  rw [Fin.sum_univ_eq_sum_range (fun z => C (b z ^ k) * axis b i s z),he]
  symm
  apply sum_subset_zero_on_sdiff (range_mono hs)
  · intro z hz
    rw [axis,ite_eq_right (mt Finset.mem_range.mpr (mem_sdiff.mp hz).2),mul_zero]
  · intro z hz
    rw [axis,ite_eq_left (mem_range.mp hz),map_pow]

theorem incr_eq_zero (i : Fin (n+1)) {s z : ℕ} (h : s < z) : incr b i s z = 0 := by
  simp [incr,axis,show ¬ z < s+1 by omega,show ¬ z < s by omega]

theorem incr_low (hb : Function.Injective b) (i : Fin (n+1))
    (s : Fin (e+1)) {k : ℕ} (hk : k < s.val) :
    ∑ z : Fin (e+1), C (b z ^ k) * incr b i s z = 0 := by
  simp only [incr,mul_sub,sum_sub_distrib]
  rw [axis_spec hb i (Nat.lt_succ_of_lt hk) s.isLt,axis_spec hb i hk s.isLt.le,sub_self]

theorem incr_spec (hb : Function.Injective b) (i : Fin (n+1))
    {k : ℕ} (hk : k ≤ e) :
    ∑ s : Fin (e+1), ∑ z : Fin (e+1), C (b z ^ k) * incr b i s z = X i^k := by
  rw [sum_comm,← axis_spec hb i (Nat.lt_succ_of_le hk) (le_refl (e+1))]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun s => incr b i s z)]
  simp only [incr,sum_range_sub (fun j => axis b i j z),show axis b i 0 z = 0 by simp [axis],sub_zero]

end
end QFT.Slopes
end
