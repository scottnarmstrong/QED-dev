/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.AssemblyKeys
public import QED.FourLoop.SetThree.Num.FinStep.ExactBase

/-!
# Masters and derivatives which are combinations of the independent integrals

Some masters and some derivatives of masters are combinations of labels which have an exact
expression by the independent integrals `cols`: the label is one of these integrals (`LabEq.unit`),
or it has an exact relation (`LabEq.of_rel`). `bigO_of_labs` is the finite check that such a
combination agrees with a row of the tables up to a given order in `d - 4`.
-/

@[expose] public section

open QED.DimReg.GaussCert (evL evL_append PolyXY CombL cmb)
open QED.Algebra.CompactCert
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_nil pv_cons mon Ent.val)
open QED.Quadrature.ListPoly (ev_nil ev_cons)

namespace QED.FourLoop.SetThree.Num.FinStep

open CtRed (Gen IsFac fc same facs_ne_zero)
open QED.FourLoop.SetThree.Num.System (key)

/-- The label `κ` is exactly the combination `r` of the integrals `cols`, near each mass outside
`badSet`. The factors of the denominators are those of `facsX`. -/
def LabEq (κ : ℕ) (r : PRow) : Prop := Near badSet fun d T => labelVal prob d T κ =
  ∑ m : Fin 87, r.red.val facsX m (d - 4) T * labelVal prob d T (cols.getD m 0)

/-- The row of the integral with the number `m`. -/
def unitRow (m : ℕ) : PRow := ⟨1, [], List.replicate m 0 ++ [0x3010102]⟩

theorem unitRow_ok : ∀ m < 87, unitOk m (unitRow m) = true := by decide +kernel

/-- An integral of `cols` is itself. -/
theorem LabEq.unit {m : ℕ} (h : m < 87) : LabEq (cols.getD m 0) (unitRow m) :=
  Near.of_forall fun d _ T _ => by
    rw [← colSum_unit (unitRow_ok m h), colSum]
    exact Finset.sum_congr rfl fun j _ => by rw [val_facsX (Nat.zero_le _)]

/-- **The check that the row `r` is the exact relation**, where the denominator `q` and the
coefficients `R` are multiplied by the integer `s`. -/
noncomputable def relOk (s : ℤ) (q : List PolyXY) (R : CombL) (r : PRow) : Bool :=
  (s != 0 && (R.all (fun u => cols.contains u.1) &&
    same 64 40 (fc s :: q) (fc r.con :: monD facsX r.exp))) &&
    (List.range 87).all fun m =>
      same 64 40 [fc s, coefOf R (cols.getD m 0)] [polyD (polyOfNat (r.num.getD m 0))]

/-- **An exact relation of a label by the integrals `cols`.** -/
theorem LabEq.of_rel (s : ℤ) {κ : ℕ} {q : List PolyXY} {R : CombL} {r : PRow}
    (h : ∀ {d t : ℝ}, Gen d t → QED.DimReg.GaussCert.facs (d : ℂ) (t : ℂ) q * prob.value d t κ =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) R) (hq : ∀ f ∈ q, IsFac f)
    (H : relOk s q R r = true) : LabEq κ r := by
  rw [relOk] at H
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_range,
    bne_iff_ne] at H
  obtain ⟨⟨h0, h1, h2⟩, h3⟩ := H
  have h0' : (s : ℝ) ≠ 0 := by exact_mod_cast h0
  refine near_gen.mono fun d T hg => ?_
  have h4 : labelVal prob d T κ = (polyComb 1 q R).val prob d T :=
    re_eq_polyComb one_ne_zero (facs_ne_zero hg hq)
      (by rw [Complex.ofReal_one, one_mul]; exact h hg)
  have h5 : ∀ t ∈ polyComb 1 q R, t.2 ∈ cols := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact h1 u hu
  have hc (c : ℤ) : evL (fc c) d T = (c : ℝ) := by simp [fc]
  rw [h4, Comb.val_eq_coef cols_nodup d T h5, sum_getD _ cols length_cols]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h6 := prod_same (h3 m m.2) d T
  have h7 := prod_same h2 d T
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hc] at h6 h7
  rw [prod_monD, Int.cast_natCast] at h7
  rw [coef_polyComb, one_mul, ← mul_div_mul_left _ _ h0', h6, h7, evL_polyD, RedRow.val, num_getD]
  rfl

/-- The value of an entry with the numerator `p`. -/
theorem entVal {n : ℕ} (p : List (List ℤ)) (h : polyOfNat n = p) (k : ℕ) (e : List ℕ)
    (F : List (List (List ℤ))) (t s : ℝ) :
    (⟨n, k, e⟩ : PEnt).ent.val F t s = pv p t s / (k * mon F e t s) := by
  subst h; rfl

/-- Unfolds the terms of the combinations `special` and of their derivatives. -/
macro "special_open" : tactic => `(tactic| simp only [specialSlope, slopeComb, Matrix.cons_val,
  Matrix.cons_val_zero, Matrix.cons_val_one, List.flatMap_cons, List.flatMap_nil,
  List.cons_append, List.nil_append])

/-- Compares the coefficients of a combination of labels with its entries. -/
macro "entry_ring" d:ident : tactic => `(tactic| (
  simp only [facsX, facs, tee, Final.fac, more, extra, List.cons_append, List.nil_append,
    mon, pv_cons, pv_nil, ev_cons, ev_nil]
  generalize $d - 4 = t
  push_cast
  ring))

/-- The value of a list of entries with labels. -/
noncomputable def labSum (L : List (PEnt × ℕ × PRow)) (d T : ℝ) : ℝ :=
  (L.map fun u => u.1.ent.val facsX (d - 4) T * labelVal prob d T u.2.1).sum

/-- **The check** that the entries `L` with the rows of their labels are the row `r`, up to the
order `w`. -/
noncomputable def labsOk (W D J K : ℕ) (E : List ℕ) (w : ℕ) (L : List (PEnt × ℕ × PRow))
    (r : PRow) : Bool :=
  (decide (r.exp.length ≤ 16) && K != 0 && ords.all fun p => decide (p + w + E.headD 0 ≤ J)) &&
    stepN W D J facsX K E ((negE, r) :: L.map fun u => (u.1, u.2.2))
      (ords.map fun p => p + w + E.headD 0)

/-- **A combination of labels with exact rows agrees with the row `r`.** -/
theorem bigO_of_labs {f : ℝ → ℝ → ℝ} {L : List (PEnt × ℕ × PRow)} {r : PRow} {W D J K : ℕ}
    {E : List ℕ} {w : ℕ} (hf : ∀ d T, f d T = labSum L d T) (hL : ∀ u ∈ L, LabEq u.2.1 u.2.2)
    (H : labsOk W D J K E w L r = true) : BigO badSet w fun d T => f d T - colSum r d T := by
  rw [labsOk] at H
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at H
  obtain ⟨⟨⟨h1, hK⟩, hJ⟩, H⟩ := H
  have h2 : BigO badSet w fun d T => ∑ m : Fin 87,
      ((L.map fun u => u.1.ent.val facsX (d - 4) T * u.2.2.red.val facsX m (d - 4) T).sum -
        r.red.val facs m (d - 4) T) * labelVal prob d T (cols.getD m 0) := BigO.sum fun m _ => by
    have hm : (m : ℕ) < (ords.map fun p => p + w + E.headD 0).length := by
      rw [List.length_map, length_ords]; exact m.2
    have hm' : (m : ℕ) < ords.length := by rw [length_ords]; exact m.2
    have h6 := stepN_bigO factorsX H hK (fun i hi => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
      exact hJ p hp) hm (n := w + ords.getD m 0) (by
        rw [List.getD_eq_getElem _ _ hm, List.getElem_map, List.getD_eq_getElem _ _ hm']
        omega)
    have h7 := h6.mul (cols_order m)
    rw [Nat.cast_add, add_neg_cancel_right] at h7
    refine h7.congr (Near.of_forall fun d _ T _ => ?_)
    change ((List.map unpack ((negE, r) :: L.map fun u => (u.1, u.2.2))).map
      fun u : QuenchedLoop.Num.Red.Ent × RedRow => u.1.val facsX (d - 4) T *
        u.2.val facsX m (d - 4) T).sum * _ = _
    simp only [List.map_cons, List.map_map, List.sum_cons, unpack, Function.comp_def, negE_val,
      val_facsX h1]
    ring
  have h3 : Near badSet fun d T => ∀ u ∈ L, labelVal prob d T u.2.1 =
      ∑ m : Fin 87, u.2.2.red.val facsX m (d - 4) T * labelVal prob d T (cols.getD m 0) := by
    clear H h2 hf
    induction L with
    | nil => exact Near.of_forall fun _ _ _ _ => by simp
    | cons a L ih =>
      refine ((hL a List.mem_cons_self).and
        (ih fun u hu => hL u (List.mem_cons_of_mem _ hu))).mono fun d T h => ?_
      exact List.forall_mem_cons.2 h
  refine h2.congr (h3.mono fun d T e => ?_)
  rw [hf, labSum, colSum]
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  clear h3 h2 H hf hL
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih fun u hu => e u (List.mem_cons_of_mem _ hu), e a List.mem_cons_self, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring

/-- **The derivative of a master which is a multiple of a label.** -/
theorem val_slope {a : Fin 91} {c : ℝ} {κ : ℕ} (h : masterSlope a = slopeOf (.inl (c, κ))) (z : ℤ)
    (hz : (dgt κ (massLine κ) : ℤ) - 6 = z) (d T : ℝ) : (masterSlope a).val prob d T =
      -z * c * labelVal prob d T (κ + 16 ^ massLine κ) := by
  rw [h, slopeOf, Comb.val]
  simp only [hz, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- A derivative which is zero: the power of the massive line is zero. -/
theorem slopeHolds_zero {a : Fin 91} {c : ℝ} {κ : ℕ} (h : masterSlope a = slopeOf (.inl (c, κ)))
    (hz : (dgt κ (massLine κ) : ℤ) - 6 = 0)
    (hs : (slope.getD a PRow.o).num.length = 0) : SlopeHolds a := by
  rw [List.length_eq_zero_iff] at hs
  refine BigO.zero.congr (Near.of_forall fun d _ T _ => ?_)
  rw [val_slope h 0 hz, colSum, Finset.sum_eq_zero fun m _ => ?_]
  · simp
  · rw [RedRow.val, num_getD, hs, List.getD_nil, show polyOfNat 0 = [] by decide +kernel]
    simp

end QED.FourLoop.SetThree.Num.FinStep

end
