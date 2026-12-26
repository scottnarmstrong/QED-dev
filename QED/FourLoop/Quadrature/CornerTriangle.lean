/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerSums
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial quadrature on a triangle including the product logarithm
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

open Finset

theorem padded {p : List ℤ} (hp : p.length ≤ 160) (x : ℝ) :
    ev p x = ∑ i ∈ range 160, (coeff p i:ℝ)*x^i := by
  rw [ev_sum]
  apply sum_subset (range_mono hp)
  intro i _ hn
  have h : p.length ≤ i := le_of_not_gt (mt mem_range.mpr hn)
  simp [List.getElem?_eq_none h]

def trig (a b : Poly) (p : List ℤ) (j : ℕ) (z : ℝ × ℝ) :=
  ((coeff b.p j:ℝ)*(z.1^j * a.eval z.1) +
    (coeff b.q j:ℝ)*(z.1^j * a.eval z.1 * log z.1)) * (z.2^j * ev p z.2) +
    (coeff b.q j:ℝ)*(z.1^j * a.eval z.1) * (z.2^j * ev p z.2 * log z.2)

theorem trig_one {a : Poly} (ha : Fits a) (b : Poly)
    {p : List ℤ} (hp : p.length ≤ 160) {j : ℕ} (hj : j ∈ range 160) :
    Has square (fun z => trig a b p j z / D) ((diagTerm a b p j:ℝ) / U^2) := by
  have hv := mem_range.mp hj
  have hs : j ≤ 160 := by omega
  have ht : j+p.length ≤ 320 := by omega
  have h := (plain ha hs).mul (coeff b.p j)
  have h' := (extra ha hs).mul (coeff b.q j)
  have t := (h.add h').prod (no_log ht)
  have r := ((plain ha hs).mul (coeff b.q j)).prod (with_log ht)
  refine ((t.add r).div D).eq (fun _ => rfl) ?_
  rw [diagTerm,U]
  push_cast
  ring

def corner (a b : Poly) (F : ℝ → ℝ) (z : ℝ × ℝ) :=
  a.eval z.1 * b.eval (z.1*z.2) * F z.2

theorem tri_integral {a b : Poly} (ha : Fits a) (hb : Fits b)
    {p : List ℤ} (hp : p.length ≤ 160) :
    Has square (corner a b (ev p)) ((diag a b p:ℝ) / U^2) := by
  refine (accumulated (fun j z => trig a b p j z / D) (f:=diagTerm a b p) (n:=160)
    (d:=(U:ℝ)^2) (fun _ hj => trig_one ha b hp hj)).of_ae ?_ rfl
  filter_upwards [both] with z hz
  rw [corner,show b.eval (z.1*z.2) = ev b.p (z.1*z.2)/D +
      ev b.q (z.1*z.2)/D * log (z.1*z.2) from rfl,
    padded hb.1,padded hb.2,Real.log_mul hz.1.1.ne' hz.2.1.ne']
  simp only [sum_div,sum_mul,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [trig,mul_pow]
  ring

end
end QFT.Corner
end
