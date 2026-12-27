/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreKernel
public import QED.FourLoop.SetThree.Num.CentreStart
public import QED.Quadrature.ColumnTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An admitted solution near `T = 4` as a sum of stored columns

The `26` columns of the disc around `T = 4` are stored with integer coefficients.

* `lowTest`: the finite tests of a column that are special to this disc.
* `Centred`: all tests of a column; most of them are part of `Column.Passed`.
* `exists_coefficients`: an admitted solution is a sum of the columns with real coefficients. The
  coefficient of the last column can be prescribed.
* `near_start`: at the points `z = 1 / q` and `z = - 1 / q` the sum of the columns is close to the
  solution, in the form that `NearCols.step` uses.
* `near_smul`: the same for a multiple of the solution.
-/

@[expose] public section

open Filter Topology Asymptotics
open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The disc around `T = 4` with the radius `7 / 4` and the weights `v`. -/
def centre (v : List ℕ) : Panel :=
  { α := ⟨16, 0⟩, η := ⟨7, 0⟩, m := 4, p := 0, a := 0, sol := [], wt := v }

/-- The tests of a stored column that are special to this disc: the polynomials are real, and the
low coefficients of the residuals are zero. -/
def lowTest (m : ℕ) (c : ComplexPanel.Column) : Bool :=
  and (c.sol.all fun s => s.2.isEmpty)
    (allN 51 fun i => lowRow ((centre []).col c) c.w (lowAt m i) i (sysRows.getD i ⟨[], []⟩))

/-- A stored column on the disc around `T = 4` with all tests. -/
def Centred (m : ℕ) (c : ComplexPanel.Column) : Prop :=
  Column m ((centre []).col c) c.w c.n c.k c.E

theorem centred_of_test {m : ℕ} {c : ComplexPanel.Column} (h0 : solTest c.a c.n c.sol = true)
    (h1 : rowsTest ((centre []).col c) sysRows c.w c.n c.k c.E 0 51 = true)
    (h2 : lowTest m c = true) : Centred m c := by
  simp only [lowTest, Bool.and_eq_true] at h2
  exact ⟨rfl, rfl, rfl, h2.1, h0, h1, allN_get h2.2⟩

/-- The tests of a column on a path contain most of the tests. -/
theorem centred_of_passed {m : ℕ} {c : ComplexPanel.Column} {v : List ℕ} {L : List Leg}
    (h : c.Passed (centre v) sysRows 51 L) (h2 : lowTest m c = true) : Centred m c := by
  have key : ∀ n ≤ 51, rowsTest ((centre []).col c) sysRows c.w c.n c.k c.E 0 n = true := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      have h3 := h.rows n (by omega)
      change (rowTest _ _ _ _ (c.E.getD (0 + n) 0) _ _ (kslope _ (List.getD _ (0 + n) _))
        (List.getD _ (0 + n) _) && rowsTest _ _ _ _ _ _ _ _) = true
      rw [ih (by omega), Bool.and_true, Nat.zero_add]
      exact h3
  exact centred_of_test h.sol (key 51 le_rfl) h2

theorem fnC_centre (v : List ℕ) (c : ComplexPanel.Column) :
    ((centre []).col c).fnC = ((centre v).col c).fnC := rfl

/-- **An admitted solution near `T = 4`** is a sum of the stored columns with real coefficients. The
coefficient `r` of the last column can be prescribed. -/
theorem exists_coefficients {S : SysData} (hS : IsFinal S) {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ}
    {W : ℕ → ℂ → ℂ} (hW : Continued S F g W) {m : ℕ} (hm : 3 ≤ m) {Cs : List ComplexPanel.Column}
    (hC : ∀ c < 26, Centred m (Cs.getD c .zero)) {p : ℕ} (hp : p.Prime) {A B : List (List ℤ)}
    (ht : StartTest (fun c => (centre []).col (Cs.getD c .zero)) p A B) (r : ℝ) :
    ∃ x : ℕ → ℝ, x 25 = r ∧ ∀ i < 51, (fun z : ℂ => W i (4 + 7 / 4 * z) -
      ∑ c ∈ Finset.range 26, (x c : ℂ) * ((centre []).col (Cs.getD c .zero)).fnC i z)
        =O[𝓝[≠] 0] fun z => z ^ ordAt m i :=
  exists_columns hS hW hm (P := fun c => (centre []).col (Cs.getD c .zero)) hC hp ht r

/-- The new errors: `Λ d Y ≤ E q ^ m (m Y - K)` for each column. -/
def startErr (m q Y K Λ : ℕ) (d E : List ℕ) : Bool := allN 26 fun c =>
  Nat.ble (Nat.mul (Nat.mul Λ (d.getD c 0)) Y)
    (Nat.mul (E.getD c 0) (Nat.mul (Nat.pow q m) (Nat.sub (Nat.mul m Y) K)))

/-- The test of the weights `u` of the start against the weights `v` of a path. -/
def weightTest (q Λ N : ℕ) (u v : List ℕ) : Bool := allN N fun i =>
  Nat.ble (Nat.mul (u.getD i 0) (Nat.pow q (shift i))) (Nat.mul Λ (v.getD i 0))

/-- **The sum of the columns at `z = ± 1 / q`** is close to the solution. -/
theorem near_start {S : SysData} (hS : IsFinal S) {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ}
    {W : ℕ → ℂ → ℂ} (hW : Continued S F g W) {m q Y K : ℕ} (hm : 3 ≤ m) (hq : 2 ≤ q) (hY : 0 < Y)
    (hK : K < m * Y) {Cs : List ComplexPanel.Column} (hlen : Cs.length = 26)
    (hC : ∀ c < 26, Centred m (Cs.getD c .zero)) {u G d : List ℕ}
    (hg : ∀ i < 51, growStart q u G Y K i = true)
    (hr : ∀ c < 26, ∀ i < 51, resStart q u (d.getD c 0) ((Cs.getD c .zero).E.getD i 0) i = true)
    {x : ℕ → ℝ} (hO : ∀ i < 51, (fun z : ℂ => W i (4 + 7 / 4 * z) -
      ∑ c ∈ Finset.range 26, (x c : ℂ) * ((centre []).col (Cs.getD c .zero)).fnC i z)
        =O[𝓝[≠] 0] fun z => z ^ ordAt m i)
    {σ : ℤ} (hσ : σ.natAbs = 1) {N Λ : ℕ} (hN : N ≤ 51) {v E : List ℕ}
    (hv : weightTest q Λ N u v = true) (hE : startErr m q Y K Λ d E = true) :
    NearCols (centre v) N Cs W x (pnt ⟨σ, 0⟩ q) E := by
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hKR : (0 : ℝ) < m * Y - K := by rw [sub_pos]; exact_mod_cast hK
  have hκ : (0 : ℝ) < m - K / Y := by rw [sub_pos, div_lt_iff₀ hYR]; exact_mod_cast hK
  have hσ' : |(σ : ℝ)| = 1 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hσ]; simp
  intro i hi
  rw [hlen]
  have key := start_at hS hW hm hq hY hK (C := 26) (P := fun c => (centre []).col (Cs.getD c .zero))
    hC hg hr hO hσ' hN (v := v) (Λ := Λ)
    (fun i hi => Nat.le_of_ble_eq_true (allN_get hv i hi)) (e := fun c => E.getD c 0)
    (fun c hc => by
      have h1 : (Λ : ℝ) * d.getD c 0 * Y ≤ E.getD c 0 * (q ^ m * (m * Y - K : ℕ)) := by
        exact_mod_cast Nat.le_of_ble_eq_true (allN_get hE c hc)
      rw [Nat.cast_sub hK.le] at h1
      push_cast at h1
      change (Λ : ℝ) * (d.getD c 0 / 2 ^ 0) / _ ≤ _
      rw [pow_zero, div_one, div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right (h1.trans_eq ?_) hYR
      field_simp) hi
  have h2 : pnt ⟨σ, 0⟩ q = (((σ : ℝ) * (1 / q) : ℝ) : ℂ) := by
    simp only [pnt]; push_cast; ring
  have h3 : (centre v).ptC (pnt ⟨σ, 0⟩ q) = 4 + 7 / 4 * (((σ : ℝ) * (1 / q) : ℝ) : ℂ) := by
    rw [h2]; simp only [Panel.ptC, centre]; push_cast; ring
  rw [h3, h2]
  simp only [fnC_centre v] at key
  exact key

/-- A multiple of the solution has the same multiple of the coefficients. -/
theorem near_smul {B : Panel} {N : ℕ} {Cs : List ComplexPanel.Column} {W : ℕ → ℂ → ℂ} {x : ℕ → ℝ}
    {z : ℂ} {E : List ℕ} (h : NearCols B N Cs W x z E) (t : ℝ) :
    NearCols B N Cs (fun i T => t * W i T) (fun c => t * x c) z E := by
  intro i hi
  have h1 := mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg t)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul] at h1
  refine le_of_eq_of_le ?_ (h1.trans_eq ?_)
  · rw [mul_sub, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun c _ => by push_cast; ring
  · rw [Complex.norm_real, Real.norm_eq_abs, mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by rw [abs_mul]; ring

end QED.FourLoop.SetThree.Num.Final
end
