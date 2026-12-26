/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerNumbers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pack a whole table of logarithmic moments by one convolution
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

namespace Table
open Packed

def hist (d : ℤ) (k : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 => (d / ((n+1:ℕ):ℤ)^(k+1)) :: hist d k n

theorem coeff_hist (d : ℤ) (k i j n : ℕ) (hn : i+j+1 = n) :
    coeff (hist d k n) i = d / ((j+1:ℕ):ℤ)^(k+1) := by
  induction i generalizing n with
  | zero => subst n; simp [hist,coeff]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [hist,coeff,List.getElem?_cons_succ]
      exact ih _ (by omega)

theorem coeff_plus (p q : List ℤ) (j : ℕ) :
    coeff (plus p q) j = coeff p j + coeff q j := by
  induction p generalizing q j with
  | nil => simp [plus,coeff]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,coeff]
    | cons b q =>
      cases j
      · simp [plus,coeff]
      · simp only [plus,coeff,List.getElem?_cons_succ];exact ih _ _

theorem coeff_scale (a : ℤ) (p : List ℤ) (j : ℕ) :
    coeff (p.map (a * ·)) j = a*coeff p j := by
  simp only [coeff,List.getElem?_map]
  cases p[j]? <;> simp

theorem convolution (p : List ℤ) (d : ℤ) (k i j n : ℕ)
    (hn : i+j+1 = n) (hl : p.length ≤ i+1) :
    coeff (times p (hist d k n)) i = weighted d k j p := by
  induction p generalizing i j with
  | nil => simp [times,coeff,weighted]
  | cons a p ih =>
    rw [times,coeff_plus,coeff_scale,coeff_hist d k i j n hn,weighted]
    congr 1
    rw [List.length_cons] at hl
    cases i with
    | zero =>
      have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst p
      rfl
    | succ i => exact ih i (j+1) (by omega) (by omega)

def down (c z : ℤ) : ℕ → ℤ
  | 0 => z
  | n+1 => rest c (down c z n)

theorem down_succ (c z : ℤ) (n : ℕ) : down c z (n+1) = down c (rest c z) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [down,ih];rfl

theorem extract {c : ℤ} (p : List ℤ) (h : Packed.mass p ≤ c) (j : ℕ) :
    first c (down c (pack c p) j) = coeff p j := by
  induction j generalizing p with
  | zero =>
    cases p with
    | nil =>
      have hh := read (a:=0) (c:=c) (z:=0) (by simpa only [abs_zero,mass] using h)
      simpa [down,pack,coeff] using hh.1
    | cons a p =>
      rw [Packed.mass] at h
      exact (read (a:=a) (c:=c) (z:=pack c p) (by have := nonneg p;omega)).1
  | succ j ih =>
    cases p with
    | nil =>
      have hh := read (a:=0) (c:=c) (z:=0) (by simpa only [abs_zero,mass] using h)
      simp only [mul_zero,add_zero] at hh
      rw [down_succ,pack,hh.2]
      simpa [pack,coeff] using ih [] h
    | cons a p =>
      rw [Packed.mass] at h
      rw [down_succ,pack,(read (a:=a) (c:=c) (z:=pack c p)
        (by have := nonneg p;omega)).2]
      exact ih p (by linarith [abs_nonneg a])

def index (d : ℤ) (n k : ℕ) (p : List ℤ) (j : ℕ) : ℤ :=
  let t := hist d k n
  let c := Packed.mass p * Packed.mass t
  first c (down c (pack c p * pack c t) (n-1-j))

theorem index_eq {d : ℤ} {k n j : ℕ} {p : List ℤ}
    (hj : j < n) (hp : j+p.length ≤ n) :
    index d n k p j = weighted d k j p := by
  unfold index
  dsimp only
  rw [←pack_times,extract _ (submultiplicative _ _)]
  exact convolution p d _ _ _ _ (by omega) (by omega)

end Table

end
end QFT.Corner
end
