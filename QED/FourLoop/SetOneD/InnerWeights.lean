/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerCheckProof
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The weights of the subtraction terms without denominators

Tactics for the hypotheses of `TermData.termForm_of_check` that connect the data of a loop with the
loop: its lines, their sum and its weight times the fourth power of the determinant of the inner
loops.
-/

@[expose] public section

namespace QED.FourLoop.QuenchedLoop.Electron

section Point

variable (p : (ℝ × ℝ) × (Fin 6 → ℝ)) (y : ℝ)

theorem point_nine : point (nine p y) 0 = p.1.1 ∧ point (nine p y) 1 = p.1.2 ∧
    point (nine p y) 2 = p.2 0 ∧ point (nine p y) 3 = p.2 1 ∧ point (nine p y) 4 = p.2 2 ∧
    point (nine p y) 5 = p.2 3 ∧ point (nine p y) 6 = p.2 4 ∧ point (nine p y) 7 = p.2 5 ∧
    point (nine p y) 8 = y := by
  simp [point, nine]

end Point

/-- The lines of a loop. -/
macro "fits_var" c:ident : tactic => `(tactic|
  (intro i
   fin_cases i <;> simp [$c:ident, LoopData.var, LoopData.lineSum, LoopData.lightVar, massParam,
     lineParam, Sparse.val_cons, point, nine, add_assoc]))

/-- The sum of the lines of a loop. -/
macro "fits_line" c:ident : tactic => `(tactic|
  (simp [$c:ident, LoopData.lineSum, Sparse.val_total, List.range_succ, Fin.sum_univ_succ,
     Sparse.val_cons, point, nine]
   try ring))

/-- The parameters of the photons in the inner loops. -/
macro "fits_energy" c:ident : tactic => `(tactic|
  (simp [$c:ident, Sparse.val_cons, point, nine, sub001122, sub001212, sub001221, sub010122,
     sub010212, sub011022, sub012012, sub012021]))

/-- The values of the polynomials in the nine variables. -/
macro "vals" c:ident d:ident : tactic => `(tactic|
  (simp only [$c:ident, $d:ident, Sparse.val_cons, Sparse.val_nil, List.map_cons, List.map_nil,
     List.prod_cons, List.prod_nil, point_nine, Nat.reduceAdd]
   push_cast))

/-- The weight of a loop, if the inner loops are independent. -/
macro "fits_weight" hp:ident c:ident d:ident : tactic => `(tactic|
  (have h1 := ($hp:ident).1.1
   have h2 := ($hp:ident).1.2
   have h3 := ($hp:ident).2
   have e0 := h3 0
   have e1 := h3 1
   have e2 := h3 2
   have e3 := h3 3
   have e4 := h3 4
   have e5 := h3 5
   simp only [Set.mem_Ioi] at h1 h2
   vals $c $d
   simp only [markWeight, waveWeight, vertexWeight, innerMark, innerWave, selfVertex]
   field_simp
   ring))

/-- The weight of a loop, if the inner loops have the common determinant `u`. -/
macro "fits_pair" u:term:max p:ident y:ident hp:ident hy:ident c:ident d:ident : tactic => `(tactic|
  (have hD : $u = Sparse.val (point (nine $p $y)) (TermData.inn $d) := by
     vals $c $d
     try simp only [crossedDet, nestedDet, Matrix.cons_val]
     ring
   have h0 := (val_pos (TermData.point_pos $hp $hy) (p := TermData.inn $d) (by decide)).ne'
   simp only [$c:ident, crossedWeight, crossedWave, nestedWeight, nestedWave, endVertex, midVertex,
     outerVertex, innerVertex, hD, Nat.reduceAdd]
   field_simp
   vals $c $d
   try simp only [Matrix.cons_val]
   ring))

end QED.FourLoop.QuenchedLoop.Electron
end
