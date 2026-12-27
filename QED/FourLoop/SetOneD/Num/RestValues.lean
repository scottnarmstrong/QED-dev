/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RestMasters
public import QED.FourLoop.SetOneD.Num.StartTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The masters at rest: comparison with the table

`masterValues`: near `d = 4` the 36 masters at `s = 0` are the combinations of the three vacuum
integrals with the coefficients of `masterTab`. The relations are those of `RestMasters`; the
coefficients are compared as polynomials in `ε`, with `d = 4 - 2 ε`.
-/

@[expose] public section

open Filter Topology
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num

open Rel

/-- A polynomial in `d` as a polynomial in `ε`, for `d = 4 - 2 ε`. -/
def inEps (l : List ℤ) : List ℤ := l.foldr (fun a r => addL [a] (mulL [4, -2] r)) []

theorem ev_inEps (x : ℝ) (l : List ℤ) : ev (inEps l) x = ev l (4 - 2 * x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : inEps (a :: l) = addL [a] (mulL [4, -2] (inEps l)) := rfl
    rw [h, ev_addL, ev_mulL, ih]
    simp only [ev_cons, ev_nil]
    push_cast
    ring

/-- The comparison of a relation with the entries `T` of the table with the denominator `D`. -/
def restK (q : List ℤ) (c T : Fin 3 → List ℤ) (D : List ℤ) : Bool :=
  (List.finRange 3).all fun v =>
    (addL (mulL (inEps (c v)) D) (mulL (inEps q) (T v))).all (· == 0)

theorem ev_zero (x : ℝ) : ∀ {l : List ℤ}, l.all (· == 0) = true → ev l x = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ev_cons, h.1, ev_zero x h.2]
    simp

theorem restK_ok {q : List ℤ} {c T : Fin 3 → List ℤ} {D : List ℤ} (h : restK q c T D = true)
    (x : ℝ) (v : Fin 3) :
    ev (c v) (4 - 2 * x) * ev D x + ev q (4 - 2 * x) * ev (T v) x = 0 := by
  have h1 := ev_zero x (List.all_eq_true.1 h v (List.mem_finRange v))
  rwa [ev_addL, ev_mulL, ev_mulL, ev_inEps, ev_inEps] at h1

theorem restTable_ok : ∀ a < 36, restKey a = masterKey a ∧ evZ (inEps (restQ a)) 1000 ≠ 0 ∧
    restK (restQ a) (restC a) (fun v => (masterTab v a).headD []) (masterDen.headD []) = true := by
  decide +kernel

/-- **The masters at rest** in terms of the three vacuum integrals. -/
theorem masterValues : MasterValues := by
  have hq : ∀ᶠ d in toFour, ∀ a : Fin 36, ev (inEps (restQ a)) (epsAt d) ≠ 0 :=
    eventually_all.2 fun a => ev_eventually_ne 1000 (restTable_ok a a.2).2.1
  filter_upwards [hq, toFour_dims, ev_eventually_ne (l := masterDen.headD []) 1000
    (by decide +kernel)] with d hq hd hD a ha
  obtain ⟨h1, -, h2⟩ := restTable_ok a ha
  have h3 := reduced a ha d hd
  have h4 := hq ⟨a, ha⟩
  have h5 := restK_ok h2 (epsAt d)
  have e : 4 - 2 * epsAt d = d := by rw [epsAt]; ring
  rw [ev_inEps, e] at h4
  rw [e] at h5
  rw [h1] at h3
  change (Point.mk (unpack sectors (masterKey a)) true).val d 0 = _
  refine mul_left_cancel₀ (mul_ne_zero h4 hD) ?_
  rw [Finset.mul_sum]
  have h6 (v : Fin 3) : ev (restQ a) d * ev (masterDen.headD []) (epsAt d) * (vacuum d v *
      (ev ((masterTab v a).headD []) (epsAt d) / ev (masterDen.headD []) (epsAt d))) =
        -(ev (masterDen.headD []) (epsAt d) * (ev (restC a v) d * vacVal d v)) := by
    have h7 := h5 v
    have h8 : vacuum d v = vacVal d v := rfl
    rw [h8]
    field_simp
    linear_combination vacVal d v * h7
  rw [Finset.sum_congr rfl fun v _ => h6 v, Finset.sum_neg_distrib, ← Finset.mul_sum]
  linear_combination ev (masterDen.headD []) (epsAt d) * h3

end QED.FourLoop.QuenchedLoop.Num
