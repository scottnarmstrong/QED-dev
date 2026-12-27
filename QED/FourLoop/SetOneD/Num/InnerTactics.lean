/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerCheck
public import QED.FourLoop.SetOneD.Num.InnerTerms
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.Ring

/-!
# Tactics for the data of the subtraction terms in the dimension `d`

They prove the fields of `Fits`: the lines, the photon parameters and the weights of a loop are the
values of the polynomials in its data.
-/

@[expose] public section

open QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num.Inner

/-- The lines of a loop. -/
macro "fits_var" c:ident : tactic => `(tactic|
  (intro i
   fin_cases i <;> simp [$c:ident, LoopData.var, LoopData.lineSum, LoopData.lightVar, massParam,
     lineParam, Sparse.val_cons, pointD_nine, add_assoc]))

/-- The sum of the lines of a loop. -/
macro "fits_line" c:ident : tactic => `(tactic|
  (simp [$c:ident, LoopData.lineSum, Sparse.val_total, List.range_succ, Fin.sum_univ_succ,
     Sparse.val_cons, pointD_nine]
   try ring))

/-- The sum `u` of the parameters of the photons in the inner loops. -/
macro "fits_energy" u:term:max p:ident y:ident e:ident c:ident : tactic => `(tactic|
  (have h : Sparse.val (pointD $p $y $e) (TermData.energy $c) = $u := by
     simp [$c:ident, Sparse.val_cons, pointD_nine]
   exact h))

/-- The values of the polynomials in the ten variables. -/
macro "vals" c:ident d:ident : tactic => `(tactic|
  (simp only [$c:ident, $d:ident, Sparse.val_cons, Sparse.val_nil, List.map_cons, List.map_nil,
     List.prod_cons, List.prod_nil, pointD_nine]
   push_cast))

/-- The weight of a loop whose inner loops have the common determinant `u`. -/
macro "fits_pair" u:term:max p:ident y:ident e:ident
    hp:ident hy:ident hd:ident c:ident d:ident : tactic => `(tactic|
  (have hD : $u = Sparse.val (pointD $p $y $e) (TermData.inn $d) := by
     vals $c $d
     try simp only [crossedDet, nestedDet, ringDet, Matrix.cons_val]
     ring
   have h0 := (val_pos (pointD_pos $hp $hy $hd) (p := TermData.inn $d) (by decide)).ne'
   simp only [$c:ident, crossedMark, crossedWave, nestedMark, nestedWave, endVertex, midVertex,
     outerVertex, innerVertex, hD]
   generalize Sparse.val (pointD $p $y $e) (TermData.inn $d) ^ (-$e / 2 : ℝ) = E
   field_simp
   vals $c $d
   try simp only [Matrix.cons_val]
   ring))

/-- All parameters are positive. -/
macro "lines_pos" hp:ident : tactic => `(tactic|
  (have h1 := ($hp:ident).1.1
   have h2 := ($hp:ident).1.2
   have h3 := ($hp:ident).2
   have e0 := h3 0
   have e1 := h3 1
   have e2 := h3 2
   have e3 := h3 3
   have e4 := h3 4
   have e5 := h3 5
   simp only [Set.mem_Ioi] at h1 h2))

/-- The weight of a loop with one power, that of `u`. -/
macro "fits_weight" u:term:max p:ident y:ident e:ident
    hp:ident c:ident d:ident : tactic => `(tactic|
  (lines_pos $hp
   have hD : Sparse.val (pointD $p $y $e) (TermData.inn $d) = $u := by
     vals $c $d
     ring
   have h0 : $u ≠ 0 := by positivity
   rw [hD]
   simp only [markWeight, waveWeight, vertexWeight, subMark, subWave, selfVertex]
   generalize $u ^ (-$e / 2 : ℝ) = E
   vals $c $d
   field_simp
   ring))

/-- The weight of a loop that is a product of two weights, with powers of `u` and of `v`. -/
macro "fits_product" u:term:max v:term:max p:ident y:ident e:ident
    hp:ident c:ident d:ident : tactic => `(tactic|
  (lines_pos $hp
   have hu : 0 < $u := by positivity
   have hv : 0 < $v := by positivity
   have hD : Sparse.val (pointD $p $y $e) (TermData.inn $d) = $u * $v := by
     vals $c $d
     ring
   rw [hD, Real.mul_rpow hu.le hv.le]
   simp only [markWeight, waveWeight, vertexWeight]
   generalize $u ^ (-$e / 2 : ℝ) = E
   generalize $v ^ (-$e / 2 : ℝ) = F
   vals $c $d
   field_simp
   ring))

end QED.FourLoop.QuenchedLoop.Num.Inner
end
