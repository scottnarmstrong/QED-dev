/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordExist
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Equal lines at rest

At `s = 0` the external momentum drops out, so two lines of a label with three loop momenta may be
equal up to the sign. `Label.joinsTo` checks that a label `l` is a label `l'` in which such lines
are joined and their powers are added, after a linear change of the loop momenta with determinant
`1` or `-1`. `Label.val_of_joinsTo`: the values at rest are the same.
-/

@[expose] public section

open Matrix QED.DimReg QED.DimReg.DilVal QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

open Sparse

namespace Sector

/-- The entry `a` of line `j` after the change `M` of the loop momenta. -/
def turn (S : Sector) (M : List (List ℤ)) (j a : ℕ) : ℤ :=
  S.row j 0 * (M.getD 0 []).getD a 0 + S.row j 1 * (M.getD 1 []).getD a 0 +
    S.row j 2 * (M.getD 2 []).getD a 0

/-- The matrix of a change of three loop momenta. -/
def turnMat (M : List (List ℤ)) : Matrix (Fin 3) (Fin 3) ℤ :=
  of fun a b => (M.getD a []).getD b 0

/-- The determinant of a change of three loop momenta. -/
def turnDet (M : List (List ℤ)) : ℤ :=
  let m := fun a b => (M.getD a []).getD b 0
  m 0 0 * m 1 1 * m 2 2 - m 0 0 * m 1 2 * m 2 1 - m 0 1 * m 1 0 * m 2 2 + m 0 1 * m 1 2 * m 2 0 +
    m 0 2 * m 1 0 * m 2 1 - m 0 2 * m 1 1 * m 2 0

theorem turnMat_det (M : List (List ℤ)) : (turnMat M).det = turnDet M := by
  rw [Matrix.det_fin_three]
  rfl

end Sector

namespace Label

/-- **The check**: line `i` of `l` is line `g i` of `l'` up to the sign, after the change `M`. -/
def joinsTo (l l' : Label) (g : List ℕ) (M : List (List ℤ)) : Bool :=
  decide (l.sector.loops = 3) && decide (l'.sector.loops = 3) && decide (l.slots = []) &&
    decide (l'.slots = []) && decide (Sector.turnDet M ^ 2 = 1) &&
    decide (g.length = l.sector.lines.length) &&
    ((List.range l.sector.lines.length).all fun i => decide (1 ≤ l.den.getD i 0) &&
      decide (g.getD i 0 < l'.sector.lines.length) &&
      decide ((l.sector.lines.getD i (0, [])).1 = (l'.sector.lines.getD (g.getD i 0) (0, [])).1) &&
      (List.range 3).all fun a => (List.range 3).all fun b =>
        decide (l.sector.row i a * l.sector.row i b =
          l'.sector.turn M (g.getD i 0) a * l'.sector.turn M (g.getD i 0) b)) &&
    (List.range l'.sector.lines.length).all fun j => decide (1 ≤ l'.den.getD j 0) &&
      decide (((List.finRange l.sector.lines.length).map
        fun i : Fin l.sector.lines.length => if g.getD i 0 = j then l.den.getD i 0 else 0).sum =
          l'.den.getD j 0)

variable {l l' : Label} {g : List ℕ} {M : List (List ℤ)}

/-- The block of the loop momenta, for three of them. -/
theorem loopBlock_apply {S : Sector} {x : ℕ → ℝ} (hx : S.Bare x) (a b : Fin S.loops) :
    loopBlock (form S x) a b =
      ∑ k ∈ Finset.range S.lines.length, ((S.row k a * S.row k b : ℤ) : ℝ) * x k := by
  change form S x a.castSucc b.castSucc = _
  rw [← Sector.val_formX hx, Sector.formX, val_range]
  simp only [val_scale, val_one, mul_one, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil]
  rfl

/-- **The Gaussian at rest** after joining equal lines. -/
theorem gauss_join {A B : Sector} (hA : A.loops = 3) (hB : B.loops = 3)
    (hM : Sector.turnDet M ^ 2 = 1) (f : Fin A.lines.length → Fin B.lines.length)
    (h1 : ∀ i : Fin A.lines.length, (A.lines.getD i (0, [])).1 = (B.lines.getD (f i) (0, [])).1)
    (h2 : ∀ i : Fin A.lines.length, ∀ a < 3, ∀ b < 3, A.row i a * A.row i b =
      B.turn M (f i) a * B.turn M (f i) b)
    (d : ℝ) (x : Fin A.lines.length → ℝ) :
    gauss A d 0 (pad 0 x) = gauss B d 0 (pad 0 (merge f x)) := by
  obtain ⟨L, la, da⟩ := A
  obtain ⟨L', lb, db⟩ := B
  dsimp only at hA hB
  subst hA hB
  have e1 : loopBlock (form (⟨3, la, da⟩ : Sector) (pad 0 x)) =
      ((Sector.turnMat M).map (Int.cast : ℤ → ℝ))ᵀ *
        loopBlock (form (⟨3, lb, db⟩ : Sector) (pad 0 (merge f x))) *
          (Sector.turnMat M).map (Int.cast : ℤ → ℝ) := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    rw [loopBlock_apply (WordData.pad_bare _ _)]
    simp only [loopBlock_apply (S := (⟨3, lb, db⟩ : Sector)) (WordData.pad_bare _ _)]
    have e2 : ∀ k, ((Sector.turn ⟨3, lb, db⟩ M k a * Sector.turn ⟨3, lb, db⟩ M k b : ℤ) : ℝ) =
        ∑ c : Fin 3, (∑ e : Fin 3, (Sector.turnMat M e a : ℝ) *
          ((Sector.row ⟨3, lb, db⟩ k e * Sector.row ⟨3, lb, db⟩ k c : ℤ) : ℝ)) *
            (Sector.turnMat M c b : ℝ) := by
      intro k
      simp only [Fin.sum_univ_three, Sector.turn, Sector.turnMat, of_apply, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, Nat.one_mod, Nat.reduceMod]
      push_cast
      ring
    have e3 : ∑ j ∈ Finset.range lb.length, ((Sector.turn ⟨3, lb, db⟩ M j a *
        Sector.turn ⟨3, lb, db⟩ M j b : ℤ) : ℝ) * pad 0 (merge f x) j =
        ∑ k ∈ Finset.range la.length, ((Sector.row ⟨3, la, da⟩ k a *
          Sector.row ⟨3, la, da⟩ k b : ℤ) : ℝ) * pad 0 x k := by
      rw [sum_merge f x fun j => ((Sector.turn ⟨3, lb, db⟩ M j a *
        Sector.turn ⟨3, lb, db⟩ M j b : ℤ) : ℝ)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [dite_eq_left (Finset.mem_range.1 hi), h2 ⟨i, Finset.mem_range.1 hi⟩ a a.2 b b.2]
    refine e3.symm.trans ?_
    simp only [e2, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => by ring
  have e4 : (loopBlock (form (⟨3, la, da⟩ : Sector) (pad 0 x))).det =
      (loopBlock (form (⟨3, lb, db⟩ : Sector) (pad 0 (merge f x)))).det := by
    have e5 : ((Sector.turnMat M).map (Int.cast : ℤ → ℝ)).det = (Sector.turnDet M : ℝ) := by
      rw [← Sector.turnMat_det]
      exact ((Int.castRingHom ℝ).map_det _).symm
    have e6 : (Sector.turnDet M : ℝ) ^ 2 = 1 := by exact_mod_cast hM
    rw [e1, det_mul, det_mul, det_transpose, e5]
    linear_combination (loopBlock (form (⟨3, lb, db⟩ : Sector) (pad 0 (merge f x)))).det * e6
  have e7 : ∑ k ∈ Finset.range lb.length, ((lb.getD k (0, [])).1 : ℝ) * pad 0 (merge f x) k =
      ∑ k ∈ Finset.range la.length, ((la.getD k (0, [])).1 : ℝ) * pad 0 x k := by
    rw [sum_merge f x fun j => ((lb.getD j (0, [])).1 : ℝ)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dite_eq_left (Finset.mem_range.1 hi)]
    have e8 := h1 ⟨i, Finset.mem_range.1 hi⟩
    dsimp only at e8
    rw [e8]
  rw [gauss_schur, gauss_schur, zero_mul, zero_mul, e4]
  dsimp only
  rw [e7]

/-- **Joining equal lines at rest does not change the value.** -/
theorem val_of_joinsTo (h : l.joinsTo l' g M = true) {d : ℝ} (hv : l'.HasValue d 0) :
    l.val d 0 = l'.val d 0 := by
  simp only [joinsTo, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, -⟩, h7⟩, h8⟩ := h
  let f : Fin l.sector.lines.length → Fin l'.sector.lines.length := fun i =>
    ⟨g.getD i 0, (h7 i i.2).1.1.2⟩
  have e1 (x) : gauss l.sector d 0 (pad 0 x) = gauss l'.sector d 0 (pad 0 (merge f x)) :=
    gauss_join h1 h2 h5 f (fun i => (h7 i i.2).1.2) (fun i => (h7 i i.2).2) d x
  have e2 (j : Fin l'.sector.lines.length) :
      merge f (fun i : Fin l.sector.lines.length => l.den.getD i 0 - 1 + 1) j =
        l'.den.getD j 0 - 1 + 1 := by
    obtain ⟨h9, h10⟩ := h8 j j.2
    rw [Nat.sub_add_cancel h9, ← h10, merge, Finset.sum_filter, ← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, Fin.ext_iff, Nat.sub_add_cancel (h7 i i.2).1.1.1]
  obtain ⟨v, hv, hr⟩ := exists_re hv
  have h9 : HasVal (fun y : Fin l'.sector.lines.length → ℝ =>
      (weight (fun j : Fin l'.sector.lines.length => l'.den.getD j 0 - 1) y : ℂ) *
        (gauss l'.sector d 0 (pad 0 y) : ℂ)) v := by
    refine hv.congr fun y _ => ?_
    rw [dens, h4, Complex.ofReal_mul]
    rfl
  have h10 : HasVal (fun x => (l.dens d 0 x : ℂ)) v := by
    refine (h9.merge (f := f) (k := fun i => l.den.getD i 0 - 1) e2).congr fun x _ => ?_
    rw [dens, h3, Complex.ofReal_mul]
    refine congrArg₂ _ rfl (congrArg _ ?_)
    exact (e1 x).symm
  have h11 : ∃ w, HasVal (fun x => (l.dens d 0 x : ℂ)) w := ⟨v, h10⟩
  rw [← hr, val, dite_eq_left h11, h11.choose_spec.unique h10]

end Label

end QED.FourLoop.QuenchedLoop.Num
