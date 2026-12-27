/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinStep.Basic

/-!
# Exact relations as reductions to the independent integrals

An exact relation of a label (`ProductRows`, `CtRed.Slopes`) has coefficients in `Z[d, T]` and a
denominator with factors such as `d - 2`, which are not in the list `facs`. `LabHolds.of_exact` is
the finite check that the truncated reduction with the factors `facs` agrees with it up to the
order `w` in `d - 4`: first the coefficients are written in `t = d - 4` over the longer list `facsX`
of factors (`exactOk`), then the difference is checked with `stepN`.

`LabHolds.of_unit` is the reduction of a label which is itself one of the integrals.
-/

@[expose] public section

open QED.DimReg.GaussCert (evL evL_nil evL_cons evL_append evL_mulL PolyXY CombL cmb facs_cons)
open QED.Algebra.CompactCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_nil pv_cons mon mon_nil Ent.val)

namespace QED.FourLoop.SetThree.Num.FinStep

open CtRed (Gen IsFac fc fd same facs_same facs_ne_zero evL_fc evL_fd)

/-! ### Polynomials in `t = d - 4` as polynomials in `d` -/

/-- A polynomial in `T`. -/
def rowD (j : ℕ) : List ℤ → PolyXY
  | [] => []
  | c :: r => (0, j, c) :: rowD (j + 1) r

theorem evL_rowD (d T : ℝ) : ∀ (r : List ℤ) (j : ℕ), evL (rowD j r) d T = T ^ j * ev r T
  | [], j => by simp [rowD, ev_nil]
  | c :: r, j => by
    rw [rowD, evL_cons, evL_rowD d T r, ev_cons]
    ring

/-- A polynomial in `t` and `T`, with `t = d - 4`. -/
def polyD : List (List ℤ) → PolyXY
  | [] => []
  | r :: p => rowD 0 r ++ QED.DimReg.GaussCert.mulL (fd 4) (polyD p)

theorem evL_polyD (d T : ℝ) : ∀ p : List (List ℤ), evL (polyD p) d T = pv p (d - 4) T
  | [] => rfl
  | r :: p => by
    have h : evL (fd 4) d T = d - 4 := by simp [fd, sub_eq_add_neg]
    rw [polyD, evL_append, evL_rowD, evL_mulL, evL_polyD d T p, pv_cons, h]
    ring

/-- The product of the powers of polynomials as a list of factors. -/
def monD : List (List (List ℤ)) → List ℕ → List PolyXY
  | f :: F, k :: e => List.replicate k (polyD f) ++ monD F e
  | _, _ => []

theorem prod_monD (d T : ℝ) : ∀ (F : List (List (List ℤ))) (e : List ℕ),
    ((monD F e).map fun f => evL f d T).prod = mon F e (d - 4) T
  | [], _ => by simp [monD, mon]
  | _ :: _, [] => by simp [monD, mon]
  | f :: F, k :: e => by
    rw [monD, mon, List.map_append, List.prod_append, prod_monD d T F e, List.map_replicate,
      List.prod_replicate, evL_polyD]

/-- Equal products of polynomials, for real numbers. -/
theorem prod_same {W D : ℕ} {F G : List PolyXY} (h : same W D F G = true) (d T : ℝ) :
    (F.map fun f => evL f d T).prod = (G.map fun f => evL f d T).prod := by
  have e (F : List PolyXY) : QED.DimReg.GaussCert.facs (d : ℂ) (T : ℂ) F =
      (((F.map fun f => evL f d T).prod : ℝ) : ℂ) := by
    induction F with
    | nil => simp
    | cons f F ih => rw [facs_cons, ih, evL_ofReal, List.map_cons, List.prod_cons]; push_cast; rfl
  have h1 := facs_same h (d : ℂ) (T : ℂ)
  rw [e, e] at h1
  exact_mod_cast h1

/-! ### More factors -/

/-- The factors `d - 2`, `d - 3`, `d - 5`, `3 d - 8`, `3 d - 10` and `(d - 4) (T - 2) - 2`. -/
def extra : List (List (List ℤ)) := [[[2], [1]], [[1], [1]], [[-1], [1]], [[4], [3]], [[2], [3]],
  [[-2], [-2, 1]]]

/-- The factors of `facs` and those of `extra`. -/
def facsX : List (List (List ℤ)) := tee :: ((Final.fac ++ more) ++ extra)

theorem factorsX : Factors badSet ((Final.fac ++ more) ++ extra) := by
  intro T h0 hT f hf
  rcases List.mem_append.1 hf with hf | hf
  · exact factors T h0 hT f hf
  · simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pv_cons, ev_cons, ev_nil]

theorem val_facsX {r : PRow} (h : r.exp.length ≤ 16) (m : ℕ) (t s : ℝ) :
    r.red.val facsX m t s = r.red.val facs m t s := by
  rw [RedRow.val, RedRow.val]
  exact congrArg (fun z => _ / (_ * z)) (mon_append extra t s facs _ h)

/-! ### The labels -/

theorem num_getD (r : PRow) (m : ℕ) : r.red.num.getD m [] = polyOfNat (r.num.getD m 0) := by
  have h : polyOfNat 0 = [] := by decide +kernel
  rw [← h]
  exact List.getD_map ..

theorem cols_nodup : cols.Nodup := by decide +kernel

theorem length_cols : cols.length = 87 := by decide +kernel

theorem sum_getD (f : ℕ → ℝ) : ∀ (l : List ℕ) {n : ℕ}, l.length = n →
    (l.map f).sum = ∑ m : Fin n, f (l.getD m 0)
  | [], n, h => by subst h; simp
  | a :: l, n, h => by
    subst h
    rw [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons, sum_getD f l rfl]
    simp

/-- The coefficient of the label `κ`. -/
def coefOf (R : CombL) (κ : ℕ) : PolyXY := R.flatMap fun u => if u.1 = κ then u.2 else []

theorem coef_polyComb (q : List PolyXY) (R : CombL) (κ : ℕ) (d T : ℝ) :
    (polyComb 1 q R).coef κ d T =
      evL (coefOf R κ) d T / (1 * (q.map fun f => evL f d T).prod) := by
  induction R with
  | nil => simp [polyComb, Comb.coef, coefOf]
  | cons u R ih =>
    rw [coefOf, List.flatMap_cons, evL_append, add_div, ← coefOf, ← ih]
    simp only [polyComb, Comb.coef, List.map_cons, List.sum_cons]
    congr 1
    split_ifs <;> simp

/-- **The check that the row `r` is the exact relation**: `r` has the denominator `q` and the
coefficients `R`, written in `t = d - 4` with the factors `facsX`. -/
noncomputable def exactOk (q : List PolyXY) (R : CombL) (r : PRow) : Bool :=
  (R.all (fun u => cols.contains u.1) && same 64 40 q (fc r.con :: monD facsX r.exp)) &&
    (List.range 87).all fun m =>
      same 64 40 [coefOf R (cols.getD m 0)] [polyD (polyOfNat (r.num.getD m 0))]

/-- **An exact relation of a label by the integrals `cols`.** -/
theorem exact_val {κ : ℕ} {q : List PolyXY} {R : CombL} {r : PRow}
    (h : ∀ {d t : ℝ}, Gen d t → QED.DimReg.GaussCert.facs (d : ℂ) (t : ℂ) q * prob.value d t κ =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) R) (hq : ∀ f ∈ q, IsFac f)
    (H : exactOk q R r = true) : Near badSet fun d T => labelVal prob d T κ =
      ∑ m : Fin 87, r.red.val facsX m (d - 4) T * labelVal prob d T (cols.getD m 0) := by
  rw [exactOk] at H
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_range] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  refine near_gen.mono fun d T hg => ?_
  have h4 : labelVal prob d T κ = (polyComb 1 q R).val prob d T :=
    re_eq_polyComb one_ne_zero (facs_ne_zero hg hq)
      (by rw [Complex.ofReal_one, one_mul]; exact h hg)
  have h5 : ∀ t ∈ polyComb 1 q R, t.2 ∈ cols := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact h1 u hu
  rw [h4, Comb.val_eq_coef cols_nodup d T h5, sum_getD _ cols length_cols]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h6 := prod_same (h3 m m.2) d T
  have h7 := prod_same h2 d T
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h6 h7
  rw [prod_monD, show evL (fc (r.con : ℤ)) d T = (r.con : ℝ) by simp [fc]] at h7
  rw [coef_polyComb, h6, h7, evL_polyD, RedRow.val, num_getD, one_mul]
  rfl

/-- The entry `1`. -/
def oneE : PEnt := ⟨0x3010102, 1, []⟩

/-- The entry `-1`. -/
def negE : PEnt := ⟨0x1010102, 1, []⟩

theorem oneE_val (F : List (List (List ℤ))) (t s : ℝ) : oneE.ent.val F t s = 1 := by
  have h : oneE.ent.num = [[1]] := by decide +kernel
  rw [Ent.val, h]
  simp [PEnt.ent, oneE, pv_cons, ev_cons, ev_nil, mon_nil]

theorem negE_val (F : List (List (List ℤ))) (t s : ℝ) : negE.ent.val F t s = -1 := by
  have h : negE.ent.num = [[-1]] := by decide +kernel
  rw [Ent.val, h]
  simp [PEnt.ent, negE, pv_cons, ev_cons, ev_nil, mon_nil]

/-- **The check that the reduction `r'` agrees with the exact row `r`** up to the order `w`. -/
noncomputable def cutOk (W D J K : ℕ) (E : List ℕ) (w : ℕ) (r r' : PRow) : Bool :=
  (decide (r'.exp.length ≤ 16) && K != 0 && ords.all fun p => decide (p + w + E.headD 0 ≤ J)) &&
    stepN W D J facsX K E [(oneE, r), (negE, r')] (ords.map fun p => p + w + E.headD 0)

/-- **A function with an exact row has the truncated reduction.** -/
theorem order_of_exact {f : ℝ → ℝ → ℝ} {r r' : PRow} {W D J K : ℕ} {E : List ℕ} {w : ℕ}
    (h : Near badSet fun d T => f d T =
      ∑ m : Fin 87, r.red.val facsX m (d - 4) T * labelVal prob d T (cols.getD m 0))
    (H : cutOk W D J K E w r r' = true) :
    BigO badSet w fun d T => f d T - colSum r' d T := by
  rw [cutOk] at H
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at H
  obtain ⟨⟨⟨h1, hK⟩, hJ⟩, H⟩ := H
  have h2 : BigO badSet w fun d T => ∑ m : Fin 87, (r.red.val facsX m (d - 4) T -
      r'.red.val facs m (d - 4) T) * labelVal prob d T (cols.getD m 0) := BigO.sum fun m _ => by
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
    change ((List.map unpack [(oneE, r), (negE, r')]).map fun u : QuenchedLoop.Num.Red.Ent ×
      RedRow => u.1.val facsX (d - 4) T * u.2.val facsX m (d - 4) T).sum * _ = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, unpack, oneE_val,
      negE_val, val_facsX h1]
    ring
  refine h2.congr (h.mono fun d T e => ?_)
  rw [e, colSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- **The reduction of a label from an exact relation.** -/
theorem LabHolds.of_exact {κ w : ℕ} {q : List PolyXY} {R : CombL} {r r' : PRow}
    (h : ∀ {d t : ℝ}, Gen d t → QED.DimReg.GaussCert.facs (d : ℂ) (t : ℂ) q * prob.value d t κ =
      cmb (prob.value d t) (d : ℂ) (t : ℂ) R) (hq : ∀ f ∈ q, IsFac f)
    (H : exactOk q R r = true) {W D J K : ℕ} {E : List ℕ}
    (H' : cutOk W D J K E w r r' = true) : LabHolds κ w r' :=
  order_of_exact (exact_val h hq H) H'

/-- The row `r` is the integral with the number `m`. -/
def unitOk (m : ℕ) (r : PRow) : Bool := decide (m < 87) && (r.con == 1 && r.exp.isEmpty) &&
  (List.range 87).all fun j => polyOfNat (r.num.getD j 0) == if j = m then [[1]] else []

theorem colSum_unit {m : ℕ} {r : PRow} (h : unitOk m r = true) (d T : ℝ) :
    colSum r d T = labelVal prob d T (cols.getD m 0) := by
  rw [unitOk] at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_range,
    List.isEmpty_iff] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  rw [colSum, Finset.sum_eq_single_of_mem (⟨m, h1⟩ : Fin 87) (Finset.mem_univ _) fun j _ hj => ?_]
  · rw [RedRow.val, num_getD, h4 m h1, PRow.red, h2, h3]
    simp [pv_cons, ev_cons, ev_nil, mon_nil]
  · rw [RedRow.val, num_getD, h4 j j.2, ite_eq_right fun e => hj (Fin.ext e)]
    simp

/-- **The reduction of a label which is one of the integrals.** -/
theorem LabHolds.of_unit {κ w m : ℕ} {r : PRow}
    (h : (unitOk m r && decide (κ = cols.getD m 0)) = true) : LabHolds κ w r := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact BigO.zero.congr (Near.of_forall fun d _ T _ => by rw [colSum_unit h.1, h.2, sub_self])

/-- Labels with the same value have the same reductions. -/
theorem LabHolds.of_eq {κ κ' w : ℕ} {r : PRow} (h : LabHolds κ' w r)
    (e : ∀ {d T : ℝ}, d ∈ Dims → 0 < T → labelVal prob d T κ = labelVal prob d T κ') :
    LabHolds κ w r :=
  BigO.congr h (Near.of_forall fun d hd T hT => by rw [e hd hT])

end QED.FourLoop.SetThree.Num.FinStep

end
