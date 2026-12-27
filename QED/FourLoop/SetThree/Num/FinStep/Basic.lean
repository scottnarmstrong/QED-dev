/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Red
public import QED.FourLoop.SetThree.Num.FinStep.Slopes
public import QED.FourLoop.SetThree.Num.FinStep.Lev
public import QED.FourLoop.SetThree.Num.System.PackedRow
public import QED.FourLoop.SetThree.Num.AssemblyFinal

/-!
# The derivatives of the masters from finite checks

`slopeOrder_of` proves `SlopeOrder a`: the derivative of the master `a` is the combination
`Σ_b D_ab` of the masters, up to the order `depth a + 1` in `t = d - 4`. The hypotheses are the
reductions of the masters (`RedHolds`) and of the derivative (`SlopeHolds`) to the integrals `cols`,
and the finite check `stepOk` for the kernel.

The factors in the denominators are `facs`. No factor but `t` vanishes at `d = 4` for `T > 0`
outside `badSet` (`factors`); this is the place where the points of `badSet` are excluded.
-/

@[expose] public section

open QED.DimReg.GaussCert
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_nil pv_cons mon mon_nil Ent.val)

namespace QED.FourLoop.SetThree.Num.FinStep

open QED.FourLoop.SetThree.Num.System (key data)

/-- The factors besides `t` and those of the closed system. -/
def more : List (List (List ℤ)) := [[[1], [2]], [[-6, 1]], [[-10, 3]], [[-4, 3]], [[2, 1]],
  [[4, 1]], [[1, 2]], [[6, -1, 1]], [[-4, 5]], [[8, -4, 1]]]

/-- **The factors of the denominators**, the first one is `t = d - 4`. -/
def facs : List (List (List ℤ)) := tee :: (Final.fac ++ more)

/-- **The factors do not vanish at `d = 4`** for `T > 0` outside `badSet`. -/
theorem factors : Factors badSet (Final.fac ++ more) := by
  intro T h0 hT f hf
  have h1 := ne_bad hT (c := 1) (by simp [badSet])
  have h2 := ne_bad hT (c := 2) (by simp [badSet])
  have h4 := ne_bad hT (c := 4) (by simp [badSet])
  have h16 := ne_bad hT (c := 16) (by simp [badSet])
  have h6 := ne_bad hT (c := 6) (by simp [badSet])
  have h10 := ne_bad hT (c := 10 / 3) (by simp [badSet])
  have h45 := ne_bad hT (c := 4 / 5) (by simp [badSet])
  have h43 := ne_bad hT (c := 4 / 3) (by simp [badSet])
  simp only [Final.fac, more, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    simp only [pv_cons, pv_nil, QED.Quadrature.ListPoly.ev_cons, QED.Quadrature.ListPoly.ev_nil] <;>
    push_cast <;> intro h
  · exact h0.ne' (by linarith)
  · exact h1 (by linarith)
  · exact h2 (by linarith)
  · exact h4 (by linarith)
  · exact h16 (by linarith)
  · norm_num at h
  · exact h6 (by linarith)
  · exact h10 (by linarith)
  · exact h43 (by linarith)
  · linarith
  · linarith
  · linarith
  · nlinarith [sq_nonneg (T - 1 / 2)]
  · exact h45 (by linarith)
  · nlinarith [sq_nonneg (T - 2)]

/-- The value of a combination of the integrals `cols`. -/
noncomputable def colSum (r : PRow) (d T : ℝ) : ℝ :=
  ∑ m : Fin 87, r.red.val facs m (d - 4) T * labelVal prob d T (cols.getD m 0)

/-- The row without entries. -/
def PRow.o : PRow := ⟨1, [], []⟩

/-- The reduction of the master `b` holds, up to the order `prec b`. -/
def RedHolds (b : Fin 91) : Prop := BigO badSet (prec.getD b 0 : ℕ) fun d T =>
  (key b).val prob d T - colSum (red.getD b PRow.o) d T

/-- The reduction of the derivative of the master `a` holds, up to the order `depth a + 1`. -/
def SlopeHolds (a : Fin 91) : Prop :=
  BigO badSet (System.depths.getD a 0 + 1 : ℕ) fun d T =>
    (masterSlope a).val prob d T - colSum (slope.getD a PRow.o) d T

/-- The value of the label `κ` is the combination `r`, up to the order `w`. -/
def LabHolds (κ w : ℕ) (r : PRow) : Prop :=
  BigO badSet w fun d T => labelVal prob d T κ - colSum r d T

/-- The reductions of all labels which occur as masters in the certificates. -/
def LevHolds : Prop := ∀ u ∈ lev, LabHolds u.1 u.2.1 u.2.2

/-- The products in the check: the coefficients `x` and `h` of the masters with their reductions,
and further products `l`. -/
def terms (x h : List PEnt) (l : List (PEnt × PRow)) : List (PEnt × PRow) :=
  x.zip red ++ (h.zip red ++ l)

/-- The value of the products `l`. -/
noncomputable def rowsVal (l : List (PEnt × PRow)) (d T : ℝ) : ℝ :=
  (l.map fun u => u.1.ent.val facs (d - 4) T * colSum u.2 d T).sum

/-- The checks of the orders and the lengths of the coefficients. -/
def coefOk (x h : List PEnt) (k : ℕ) : Bool :=
  decide (x.length ≤ 91) && decide (h.length ≤ 91) && x.all (fun e => decide (e.exp.length ≤ 6)) &&
    (x.zip prec).all (fun u => ordOk k u.2 u.1.ent) && h.all fun e => ordOk k 0 e.ent

/-- **The finite check** of `Σ_b (x_b + h_b) K_b + l = 0` up to the order `k`. `l`: products with
combinations of the integrals `cols`, `x`: the claimed coefficients of the masters, `h`: higher
orders of the coefficients, `K` and `E`: the common denominator, `W`, `D`, `J`: the sizes. -/
noncomputable def sumOk (W D J K : ℕ) (E : List ℕ) (k : ℕ) (l : List (PEnt × PRow))
    (x h : List PEnt) : Bool :=
  (coefOk x h k && K != 0 && ords.all fun p => decide (p + k + E.headD 0 ≤ J)) &&
    stepN W D J facs K E (terms x h l) (ords.map fun p => p + k + E.headD 0)

/-- **The finite check** of `Σ_b (x_b + h_b) K_b = r` up to the order `k`. -/
noncomputable def stepOk (W D J K : ℕ) (E : List ℕ) (k : ℕ) (r : PRow) (x h : List PEnt) : Bool :=
  sumOk W D J K E k [(⟨0x1010102, 1, []⟩, r)] x h

theorem length_red : red.length = 91 := by decide +kernel
theorem length_prec : prec.length = 91 := by decide +kernel
theorem length_ords : ords.length = 87 := by decide +kernel

/-- The integrals `cols` have poles of the orders `ords`. -/
theorem cols_order (m : Fin 87) :
    BigO badSet (-((ords.getD m 0 : ℕ) : ℤ)) fun d T => labelVal prob d T (cols.getD m 0) := by
  have h : ∀ m : Fin 87, (cols.getD m 0, ords.getD m 0) ∈ poleList := by decide +kernel
  exact (poles_poleList _ (h m)).superset (Finset.empty_subset _)

theorem PEnt.val_o (F : List (List (List ℤ))) (t s : ℝ) : PEnt.o.ent.val F t s = 0 := by
  have h : PEnt.o.ent.num = [] := rfl
  simp [Ent.val, h]

theorem sum_colSum (l : List (PEnt × PRow)) (d T : ℝ) :
    (l.map fun u => u.1.ent.val facs (d - 4) T * colSum u.2 d T).sum = ∑ m : Fin 87,
      (l.map fun u => u.1.ent.val facs (d - 4) T * u.2.red.val facs m (d - 4) T).sum *
        labelVal prob d T (cols.getD m 0) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
    simp only [colSum, Finset.mul_sum, mul_assoc]

theorem val_neg_one (F : List (List (List ℤ))) (t s : ℝ) :
    (⟨0x1010102, 1, []⟩ : PEnt).ent.val F t s = -1 := by
  have h : (⟨0x1010102, 1, []⟩ : PEnt).ent.num = [[-1]] := by decide +kernel
  rw [Ent.val, h]
  simp [PEnt.ent, pv_cons, QED.Quadrature.ListPoly.ev_cons, QED.Quadrature.ListPoly.ev_nil,
    mon_nil]

/-- **The conclusion from the finite check**, for any function `f` with the reduction `-l`. -/
theorem order_of {W D J K : ℕ} {E : List ℕ} {k : ℕ} {l : List (PEnt × PRow)} {x h : List PEnt}
    (H : sumOk W D J K E k l x h = true) (hR : ∀ b, RedHolds b) {f : ℝ → ℝ → ℝ}
    (hf : BigO badSet k fun d T => f d T + rowsVal l d T) :
    BigO badSet k fun d T => f d T -
      ∑ b : Fin 91, (x.getD b PEnt.o).ent.val facs (d - 4) T * (key b).val prob d T := by
  rw [sumOk, coefOk] at H
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, h5⟩, hK⟩, hJ⟩, H⟩ := H
  have hord : ∀ (b : Fin 91), BigO badSet ((k : ℤ) - (prec.getD b 0 : ℕ)) fun d T =>
      (x.getD b PEnt.o).ent.val facs (d - 4) T := fun b => by
    by_cases hb : (b : ℕ) < x.length
    · refine ordOk_bigO factors (h4 (x.getD b PEnt.o, prec.getD b 0) ?_)
      have hb' : (b : ℕ) < prec.length := by rw [length_prec]; exact b.2
      rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hb']
      exact List.mem_iff_getElem.2 ⟨b, by simpa using ⟨hb, hb'⟩, by simp⟩
    · rw [List.getD_eq_default _ _ (not_lt.1 hb)]
      exact BigO.zero.congr (Near.of_forall fun d _ T _ => (PEnt.val_o _ _ _).symm)
  have hhigh : ∀ (b : Fin 91), BigO badSet (k : ℤ) fun d T =>
      (h.getD b PEnt.o).ent.val facs (d - 4) T := fun b => by
    by_cases hb : (b : ℕ) < h.length
    · have := ordOk_bigO factors (h5 (h.getD b PEnt.o)
        (by rw [List.getD_eq_getElem _ _ hb]; exact List.getElem_mem hb))
      rwa [Nat.cast_zero, sub_zero] at this
    · rw [List.getD_eq_default _ _ (not_lt.1 hb)]
      exact BigO.zero.congr (Near.of_forall fun d _ T _ => (PEnt.val_o _ _ _).symm)
  have hf' : BigO badSet k fun d T => f d T - ∑ m : Fin 87,
      (-(l.map fun u => u.1.ent.val facs (d - 4) T * u.2.red.val facs m (d - 4) T).sum) *
        labelVal prob d T (cols.getD m 0) := by
    refine hf.congr (Near.of_forall fun d _ T _ => ?_)
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [rowsVal, sum_colSum]
  refine bigO_step (w := fun b => (prec.getD b 0 : ℕ)) (p := fun m => (ords.getD m 0 : ℕ))
    (R := fun m d T =>
      -(l.map fun u => u.1.ent.val facs (d - 4) T * u.2.red.val facs m (d - 4) T).sum)
    (v := fun m d T => labelVal prob d T (cols.getD m 0))
    (A := fun b m d T => (red.getD b PRow.o).red.val facs m (d - 4) T)
    (y := fun b d T => (h.getD b PEnt.o).ent.val facs (d - 4) T)
    hf' hR masters_order cols_order hord (fun b => (hhigh b).le (by simp)) hhigh fun m => ?_
  have hm : (m : ℕ) < (ords.map fun p => p + k + E.headD 0).length := by
    rw [List.length_map, length_ords]; exact m.2
  have hm' : (m : ℕ) < ords.length := by rw [length_ords]; exact m.2
  have h6 := stepN_bigO factors H hK (fun i hi => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    exact hJ p hp) hm (n := k + ords.getD m 0) (by
      rw [List.getD_eq_getElem _ _ hm, List.getElem_map, List.getD_eq_getElem _ _ hm']
      omega)
  rw [Nat.cast_add] at h6
  refine h6.congr (Near.of_forall fun d _ T _ => ?_)
  have h7 : ∀ y : List PEnt, y.length ≤ 91 → ((y.zip red).map fun u : PEnt × PRow =>
      u.1.ent.val facs (d - 4) T * u.2.red.val facs m (d - 4) T).sum = ∑ b : Fin 91,
        (y.getD b PEnt.o).ent.val facs (d - 4) T * (red.getD b PRow.o).red.val facs m (d - 4) T :=
    fun y hy => sum_zip (g := fun (e : PEnt) (q : PRow) =>
      e.ent.val facs (d - 4) T * q.red.val facs m (d - 4) T) PRow.o
      (fun q => by simp [PEnt.val_o]) y red length_red hy
  change ((List.map unpack (terms x h l)).map fun u : QuenchedLoop.Num.Red.Ent × RedRow =>
    u.1.val facs (d - 4) T * u.2.val facs m (d - 4) T).sum = _
  rw [List.map_map, terms, List.map_append, List.map_append, List.sum_append, List.sum_append]
  have h9 := h7 x h1
  have h10 := h7 h h2
  simp only [add_mul, Finset.sum_add_distrib, ← h9, ← h10, unpack, Function.comp_def]
  ring

/-- **The derivative of a master from the finite check** and the reductions. -/
theorem slopeOrder_of {a : Fin 91} {W D J K : ℕ} {E : List ℕ} {h : List PEnt}
    (H : stepOk W D J K E (System.depths.getD a 0 + 1) (slope.getD a PRow.o)
      (System.dNat.getD a []) h = true)
    (hR : ∀ b, RedHolds b) (hr : SlopeHolds a) : SlopeOrder a := by
  rw [stepOk] at H
  have h1 := order_of H hR (hr.congr (Near.of_forall fun d _ T _ => by
    simp only [rowsVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_neg_one]
    ring))
  rw [sumOk, coefOk] at H
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at H
  have h3 := H.1.1.1.1.1.2
  rw [SlopeOrder]
  refine (h1.congr (Near.of_forall fun d _ T _ => ?_)).le (by push_cast; rfl)
  refine congrArg _ ((Finset.sum_congr rfl fun b _ => ?_).trans
    (Reduction.val_derivComb (P := prob) (system badSet) a d T).symm)
  change _ * _ = data.dF d T a b * (key b).val prob d T
  refine congrArg (· * _) ?_
  have h4 := System.dm_getD a
  have h5 : ((System.dNat.getD a []).map PEnt.ent).getD b .o =
      ((System.dNat.getD a []).getD b PEnt.o).ent := List.getD_map (d := PEnt.o) ..
  rw [SysData.dF, h4, h5, Ent.val, Ent.val]
  have h6 : ((System.dNat.getD a []).getD b PEnt.o).ent.exp.length ≤ 6 := by
    by_cases hb : (b : ℕ) < (System.dNat.getD a []).length
    · exact h3 _ (by rw [List.getD_eq_getElem _ _ hb]; exact List.getElem_mem hb)
    · rw [List.getD_eq_default _ _ (not_lt.1 hb)]
      exact Nat.zero_le _
  exact congrArg (fun z => _ / (_ * z)) (mon_append more (d - 4) T (tee :: Final.fac) _ h6)

end QED.FourLoop.SetThree.Num.FinStep

end
