/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring

/-!
# Univariate integer polynomials for checked quadrature

Lists store low powers first. The interpretation uses Horner evaluation.
A computed product may carry harmless trailing zeros.
-/

@[expose] public section
open Finset
namespace QFT.IntSeries

noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x * ev p x

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b) :: plus p q

def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => plus (q.map (a * ·)) (0 :: times p q)

def power (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n+1 => times p (power p n)

theorem ev_sum (p : List ℤ) (x : ℝ) :
    ev p x = ∑ i ∈ range p.length, ((p[i]?.getD 0:ℤ):ℝ)*x^i := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    rw [ev,ih,List.length_cons,Finset.sum_range_succ',Finset.mul_sum]
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    exact sum_congr rfl (fun i _ => by rw [pow_succ]; ring)

theorem ev_plus (p q : List ℤ) (x : ℝ) : ev (plus p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [ev,plus]
    | cons b q =>
      rw [plus,ev,ev,ev,ih,Int.cast_add]
      ring

theorem ev_scale (a : ℤ) (p : List ℤ) (x : ℝ) :
    ev (p.map (a * ·)) x = a * ev p x := by
  induction p with
  | nil => simp [ev]
  | cons b p ih =>
    simp only [List.map_cons,ev,ih,Int.cast_mul]
    ring

theorem ev_times (p q : List ℤ) (x : ℝ) :
    ev (times p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [ev,times]
  | cons a p ih =>
    rw [times,ev_plus,ev_scale,ev,ev,ih,Int.cast_zero]
    ring

theorem ev_power (p : List ℤ) (n : ℕ) (x : ℝ) : ev (power p n) x = ev p x ^ n := by
  induction n with
  | zero => simp [power,ev]
  | succ n ih => rw [power,ev_times,ih,pow_succ']

theorem len_times (p q : List ℤ) : (times p q).length ≤ p.length + q.length := by
  have h (a b : List ℤ) : (plus a b).length = max a.length b.length := by
    induction a generalizing b with
    | nil => simp [plus]
    | cons t a ih =>
      cases b with
      | nil => simp [plus]
      | cons u b =>
        simp only [plus,List.length_cons,ih]
        omega
  induction p with
  | nil => simp [times]
  | cons a p ih =>
    rw [times,h,List.length_map,List.length_cons,List.length_cons]
    omega

theorem len_power (p : List ℤ) (n : ℕ) : (power p n).length ≤ n*p.length + 1 := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power,Nat.succ_mul]
    exact (len_times _ _).trans (by omega)

end QFT.IntSeries
end
