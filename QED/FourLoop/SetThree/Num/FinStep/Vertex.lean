/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Basic
public import QED.FourLoop.SetThree.Num.FinStep.Pairs

/-!
# The vertex from a finite check

`vertexOrder_of` proves `VertexOrder`: the sum of the 19 pairs and the counterterms is the row of the
closed system, up to the order `1` in `d - 4`. The hypotheses are the reductions of the masters
(`RedHolds`), of the pairs (`PairsHold`) and of the counterterms (`CtHolds`) to the integrals `cols`,
and the finite check `sumOk` for the kernel.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_nil pv_cons mon mon_nil Ent.val)

namespace QED.FourLoop.SetThree.Num.FinStep

open QED.FourLoop.SetThree.Num.System (key data)

/-- The reductions of the pairs, in the order of `pairComb`. -/
def pairRed : Fin 10 → Fin 3 → PRow :=
  ![![pairA0, pairA1, PRow.o], ![pairB0, pairB1, pairB2], ![pairC0, pairC1, PRow.o],
    ![pairD0, pairD1, pairD2], ![PRow.o, PRow.o, PRow.o], ![PRow.o, PRow.o, PRow.o],
    ![pairG0, PRow.o, pairG2], ![pairH0, pairH1, PRow.o], ![pairI0, pairI1, PRow.o],
    ![pairJ0, pairJ1, pairJ2]]

/-- **The reductions of the 19 pairs hold** up to the order `1`. -/
def PairsHold : Prop := ∀ u ∈ pairs, BigO badSet 1 fun d T =>
  (pairComb u.1 u.2.1).val prob d T - colSum (pairRed u.1 u.2.1) d T

/-- **The reduction of the counterterms holds** up to the order `1`. -/
def CtHolds : Prop := BigO badSet 1 fun d T => CtRed.ctRed.val prob d T - colSum ctRow d T

/-- The entry `-c` for the multiplicity `c = 1` or `c = 2` of a pair. -/
def negEnt (c : ℕ) : PEnt := if c = 1 then ⟨0x1010102, 1, []⟩ else ⟨0x2010103, 1, []⟩

/-- The pairs and the counterterms with the factors `-1` and `-2`. -/
def vertexRows : List (PEnt × PRow) :=
  pairs.map (fun u => (negEnt u.2.2, pairRed u.1 u.2.1)) ++ [(⟨0x1010102, 1, []⟩, ctRow)]

/-- The row of the closed system for the vertex as entries. -/
def vertexEnts : List PEnt := System.vertexNat.map fun x => ⟨x, 9, [2, 3, 2, 3, 4, 0]⟩

theorem val_negEnt {u : Fin 10 × Fin 3 × ℕ} (hu : u ∈ pairs) (F : List (List (List ℤ)))
    (t s : ℝ) : (negEnt u.2.2).ent.val F t s = -u.2.2 := by
  have h : ∀ u ∈ pairs, u.2.2 = 1 ∨ u.2.2 = 2 := by decide
  rcases h u hu with h | h
  · rw [h, negEnt, ite_eq_left rfl, val_neg_one, Nat.cast_one]
  · rw [h, negEnt, ite_eq_right (by decide)]
    have h : (⟨0x2010103, 1, []⟩ : PEnt).ent.num = [[-2]] := by decide +kernel
    rw [Ent.val, h]
    simp [PEnt.ent, pv_cons, QED.Quadrature.ListPoly.ev_cons, QED.Quadrature.ListPoly.ev_nil,
      mon_nil]

theorem val_vertexEnts (b : ℕ) (d T : ℝ) :
    (vertexEnts.getD b PEnt.o).ent.val facs (d - 4) T =
      pv (data.rm.getD b []) (d - 4) T / ((d - 4) ^ data.τ * data.den data.rk data.re d T) := by
  have h1 : data.rm = System.vertexNat.map polyOfNat := rfl
  rw [h1, vertexEnts]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases System.vertexNat[b]? with
  | none => simp [PEnt.val_o, pv_nil]
  | some x =>
    change pv (polyOfNat x) (d - 4) T / (((9 : ℕ) : ℝ) * mon facs [2, 3, 2, 3, 4, 0] (d - 4) T) =
      pv (polyOfNat x) (d - 4) T / ((d - 4) ^ 2 * (((9 : ℕ) : ℝ) *
        mon Final.fac [3, 2, 3, 4, 0] (d - 4) T))
    rw [show facs = (tee :: Final.fac) ++ more from rfl, mon_append _ _ _ _ _ (by decide),
      mon_tee]
    ring

/-- A polynomial with integer coefficients does not vanish at a real point if it does not vanish
there as a complex polynomial. -/
theorem eval_ne_of_complex {p : QED.Algebra.CompactCert.Poly3} {T : ℝ}
    (h : p.eval (T : ℂ) 0 1 ≠ 0) : p.eval T 0 1 ≠ 0 := fun h1 => h (by
  have h2 := eval_ofReal p T 0 1
  rw [h1] at h2
  simpa using h2)

theorem sum_pair {α : Type*} (c a b : α → ℝ) (l : List α) :
    (l.map fun u => c u * (a u - b u)).sum =
      (l.map fun u => c u * a u).sum + (l.map fun u => -c u * b u).sum := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- **The vertex from the finite check** and the reductions. -/
theorem vertexOrder_of {W D J K : ℕ} {E : List ℕ} {h : List PEnt}
    (H : sumOk W D J K E 1 vertexRows vertexEnts h = true) (hR : ∀ b, RedHolds b)
    (hP : PairsHold) (hC : CtHolds) : VertexOrder := by
  have h1 : BigO badSet ((1 : ℕ) : ℤ) fun d T => (vertexRed pairComb CtRed.ctRed).val prob d T +
      rowsVal vertexRows d T := by
    refine ((BigO.list_sum (l := pairs) (f := fun u d T => (u.2.2 : ℝ) *
      ((pairComb u.1 u.2.1).val prob d T - colSum (pairRed u.1 u.2.1) d T)) fun u hu => ?_).add
        hC).congr (Near.of_forall fun d _ T _ => ?_)
    · have h2 : BigO badSet 0 fun _ _ => (u.2.2 : ℝ) := fun T₀ _ _ =>
        ⟨|(u.2.2 : ℝ)|, Filter.Eventually.of_forall fun p => by simp⟩
      simpa using h2.mul (hP u hu)
    · have h3 : (pairs.map fun u => (negEnt u.2.2).ent.val facs (d - 4) T *
          colSum (pairRed u.1 u.2.1) d T).sum =
          (pairs.map fun u => -(u.2.2 : ℝ) * colSum (pairRed u.1 u.2.1) d T).sum :=
        congrArg List.sum (List.map_congr_left fun u hu => by rw [val_negEnt hu])
      rw [rowsVal, vertexRows, List.map_append, List.sum_append, List.map_map]
      rw [sum_pair (fun u : Fin 10 × Fin 3 × ℕ => (u.2.2 : ℝ))]
      simp only [Function.comp_def, h3, vertexRed, Comb.val_append, Comb.val_flatMap,
        Comb.val_scale, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_neg_one]
      ring
  refine (order_of H hR h1).congr (Near.of_forall fun d _ T _ => ?_)
  refine congrArg _ ((Finset.sum_congr rfl fun b _ => ?_).trans
    (Reduction.val_rowComb (P := prob) (system badSet) d T).symm)
  exact congrArg (· * _) (val_vertexEnts b d T)

end QED.FourLoop.SetThree.Num.FinStep

end
