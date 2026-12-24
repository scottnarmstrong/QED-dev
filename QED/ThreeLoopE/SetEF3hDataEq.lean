/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3hDataChk
import QED.ThreeLoopE.SetEF3hNumEq
import QED.ThreeLoopE.SetEThmRVan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The data of f3h for Theorem R are the density `fhSharp`

`dens_eq`: `(d - 2) * data.dens d α = 2 * fhSharp d α` for positive parameters and every `d`.
-/

public section

namespace QED.ThreeLoopE.SetEF3h.R

open ThmR ThmR.Ex SetEF3h

variable {α : Fin 6 → ℝ}

/-- The packed variables at a parameter point, for the blocks `s`, `t` in the outer loop. -/
noncomputable def zZ (d : ℂ) (α : Fin 6 → ℝ) (s t : Bool) : Fin 10 → ℂ :=
  let b := α 3 + fhDel s t α
  ![(fhPtC α).w₁ / 2, (fhPtC α).x₁, (fhPtC α).w₂ / 2, (fhPtC α).x₂, ((1 / (α 0 + b) : ℝ) : ℂ) / 2,
    ((b / (α 0 + b) : ℝ) : ℂ), fhDel true false α, fhDel false true α, 0, d]

/-- The denominator of `b`. -/
noncomputable def mm (s t : Bool) (α : Fin 6 → ℝ) : ℝ :=
  (if s then α 1 + α 4 else 1) * if t then α 2 + α 5 else 1

theorem zP_zZ (d : ℂ) (s t : Bool) : zP (zZ d α s t) = fhPtC α := by
  simp [zP, zZ, mul_div_cancel₀]

theorem zM_zZ (d : ℂ) (s t : Bool) : zM (zZ d α s t) = fhM d (α 3 + fhDel s t α) α := by
  simp [zM, zZ, fhM, mul_div_cancel₀]

theorem ev_al : ev (al 0) (ext α) = α 0 ∧ ev (al 1) (ext α) = α 1 ∧ ev (al 2) (ext α) = α 2 ∧
    ev (al 3) (ext α) = α 3 ∧ ev (al 4) (ext α) = α 4 ∧ ev (al 5) (ext α) = α 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [al, ev, evM, ext, List.range_succ]

theorem ev_pB (s : Bool) (i : ℕ) : ev (pB s i) (ext α) =
    if s then ev (al i) (ext α) + ev (al (i + 3)) (ext α) else 1 := by
  cases s <;> simp [pB, ev, evM, List.replicate_succ]

theorem ev_pb (h : ∀ i, 0 < α i) (s t : Bool) :
    ev (pb s t) (ext α) = (mm s t α * (α 3 + fhDel s t α) : ℝ) := by
  have h1 : (α 1 + α 4 : ℂ) ≠ 0 := mod_cast (add_pos (h 1) (h 4)).ne'
  have h2 : (α 2 + α 5 : ℂ) ≠ 0 := mod_cast (add_pos (h 2) (h 5)).ne'
  cases s <;> cases t <;> simp [pb, ev_append, ev_pmul, ev_pB, ev_al, mm, fhDel] <;>
    try field_simp

theorem getD_map {β γ : Type*} (f : β → γ) (l : List β) (n : ℕ) (d : β) :
    (l.map f).getD n (f d) = f (l.getD n d) := by simp [List.getD]

theorem ev_p (k : ℕ) (x : ℕ → ℂ) : ev (data.p k) x = ev (polys.getD k []) x := by
  rw [Data.p, geoP, ← ev_col (polys.getD k []), ← getD_map col]; rfl

theorem polys_at {j : ℕ} (hj : j < 4) {s t : Bool} (e : bts.getD j default = (s, t)) :
    let P := pmul (pB s 1) (pB t 2)
    let V := pmul P (al 0) ++ pb s t
    polys.getD (4 * j) [] = pmul (pmul (pB (!s) 1) (pB (!t) 2)) V ∧
      polys.getD (4 * j + 1) [] = V ∧ polys.getD (4 * j + 2) [] = pmul (pb s t) (pb s t) ∧
      polys.getD (4 * j + 3) [] = pmul P V ∧ atoms.getD (6 + 2 * j) ([], 0) = (P, 4 * j + 1) ∧
      atoms.getD (7 + 2 * j) ([], 0) = (pb s t, 4 * j + 1) := by
  interval_cases j <;> cases e <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The values of the polynomials and of the atoms `r`, `y` of the pair `j`. -/
theorem geo_val (h : ∀ i, 0 < α i) {j : ℕ} (hj : j < 4) {s t : Bool}
    (e : bts.getD j default = (s, t)) : let b := α 3 + fhDel s t α; let x := ext α
    ev (data.p (4 * j)) x = (fhU b α : ℝ) ∧
      ev (data.p (4 * j + 2)) x / ev (data.p (4 * j + 3)) x = (b ^ 2 / (α 0 + b) : ℝ) ∧
      ev (atoms.getD (6 + 2 * j) ([], 0)).1 x / ev (data.p (4 * j + 1)) x = (1 / (α 0 + b) : ℝ) ∧
      ev (atoms.getD (7 + 2 * j) ([], 0)).1 x / ev (data.p (4 * j + 1)) x =
        (b / (α 0 + b) : ℝ) := by
  obtain ⟨p0, p1, p2, p3, a0, a1⟩ := polys_at hj e
  have hm : mm s t α ≠ 0 := by
    have := h 1; have := h 2; have := h 4; have := h 5
    unfold mm; split_ifs <;> positivity
  have hb : α 0 + (α 3 + fhDel s t α) ≠ 0 := by
    have := h 0; have := h 3; have := fhDel_nonneg h s t; linarith
  have hP : ev (pmul (pB s 1) (pB t 2)) (ext α) = (mm s t α : ℝ) := by
    cases s <;> cases t <;> simp [ev_pmul, ev_pB, mm, ev_al]
  have hQ : ev (pmul (pB (!s) 1) (pB (!t) 2)) (ext α) * (mm s t α : ℝ) =
      ((α 1 + α 4) * (α 2 + α 5) : ℝ) := by
    rw [← hP, ev_pmul, ev_pmul]
    cases s <;> cases t <;> simp [ev_pB, ev_al, mul_comm]
  have hV : ev (pmul (pmul (pB s 1) (pB t 2)) (al 0) ++ pb s t) (ext α) =
      (mm s t α * (α 0 + (α 3 + fhDel s t α)) : ℝ) := by
    rw [ev_append, ev_pmul, hP, ev_pb h, ev_al.1]; push_cast; ring
  simp only [ev_p, p0, p1, p2, p3, a0, a1]
  have hB := ev_pb h s t
  generalize α 3 + fhDel s t α = b at hb hV hB ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ev_pmul, hV, Complex.ofReal_mul, ← mul_assoc, hQ, fhU]; push_cast; ring
  · rw [ev_pmul, ev_pmul, hV, hP, hB]; norm_cast; field_simp
  · rw [hP, hV]; norm_cast; field_simp
  · rw [hB, hV]; norm_cast; field_simp

/-- The values of the polynomials of the blocks. -/
theorem block_val (α : Fin 6 → ℝ) : let x := ext α
    ev (data.p 16) x = α 1 + α 4 ∧ ev (data.p 17) x = α 2 + α 5 ∧ ev (data.p 18) x = α 4 ^ 2 ∧
      ev (data.p 19) x = α 5 ^ 2 ∧ ev (data.p 20) x = α 1 ∧ ev (data.p 21) x = α 2 ∧
      ev (pB false 0) x = 1 := by
  simp only [ev_p]
  refine ⟨?_, ?_, ?_, ?_, ev_al.2.1, ev_al.2.2.1, by simp [ev_pB]⟩
  · change ev (pB true 1) _ = _; simp [ev_pB, ev_al]
  · change ev (pB true 2) _ = _; simp [ev_pB, ev_al]
  · change ev (pmul (al 4) (al 4)) _ = _; simp [ev_pmul, ev_al, sq]
  · change ev (pmul (al 5) (al 5)) _ = _; simp [ev_pmul, ev_al, sq]

/-- The packed variables have the values of the atoms. -/
theorem atE_val (h : ∀ i, 0 < α i) (d : ℂ) {j : ℕ} (hj : j < 4) {s t : Bool}
    (e : bts.getD j default = (s, t)) {a : ℕ} (ha : a < 6 ∨ a = 6 + 2 * j ∨ a = 7 + 2 * j) :
    (atE j a).val (zZ d α s t) =
      ev (data.at a).1 (ext α) / ev (data.p (data.at a).2) (ext α) := by
  have g : data.at a = (fun a : ThmR.Poly × ℕ => (col a.1, a.2)) (atoms.getD a ([], 0)) := by
    rw [Data.at, geoA]; exact getD_map _ atoms a ([], 0)
  obtain ⟨-, -, -, -, a0, a1⟩ := polys_at hj e
  obtain ⟨-, -, v0, v1⟩ := geo_val h hj e
  rw [g]
  simp only [ev_col]
  rcases ha with ha | rfl | rfl
  · obtain ⟨g1, g2, -, -, -, -, o⟩ := block_val α
    rw [atE, ite_eq_right (by omega), ite_eq_right (by omega)]
    interval_cases a
    · change (c 2 * v 0).val _ = ev (pB false 0) _ / ev (data.p 16) _
      rw [o, g1]; simp [zZ, fhPtC, fhPt, mul_div_cancel₀]
    · change (v 1).val _ = ev (al 4) _ / ev (data.p 16) _
      rw [g1]; simp [zZ, fhPtC, fhPt, ev_al]
    · change (c 2 * v 2).val _ = ev (pB false 0) _ / ev (data.p 17) _
      rw [o, g2]; simp [zZ, fhPtC, fhPt, mul_div_cancel₀]
    · change (v 3).val _ = ev (al 5) _ / ev (data.p 17) _
      rw [g2]; simp [zZ, fhPtC, fhPt, ev_al]
    · change (v 6).val _ = ev (pmul (al 1) (al 4)) _ / ev (data.p 16) _
      rw [g1]; simp [zZ, fhDel, ev_pmul, ev_al]
    · change (v 7).val _ = ev (pmul (al 2) (al 5)) _ / ev (data.p 17) _
      rw [g2]; simp [zZ, fhDel, ev_pmul, ev_al]
  · rw [a0] at v0 ⊢
    rw [v0]; simp [atE, zZ, mul_div_cancel₀]
  · rw [a1] at v1 ⊢
    rw [v1]; simp [atE, zZ]

theorem numE_val (h : ∀ i, 0 < α i) (d : ℂ) {j : ℕ} (hj : j < 4) {s t : Bool}
    (e : bts.getD j default = (s, t)) (l : List (List ℤ × List (ℕ × ℕ)))
    (hl : ∀ m ∈ l, ∀ p ∈ m.2, p.1 < 6 ∨ p.1 = 6 + 2 * j ∨ p.1 = 7 + 2 * j) :
    (numE j l).val (zZ d α s t) = (l.map fun m => evC m.1 d * data.evA m.2 (ext α)).sum := by
  have hc (p : List ℤ) : QED.Algebra.IBPCert.Poly.eval d p = evC p d := by
    induction p with
    | nil => rfl
    | cons a p ih => rw [QED.Algebra.IBPCert.Poly.eval_cons, ih, evC]
  have hm (m : List (ℕ × ℕ)) (hm : ∀ p ∈ m, p.1 < 6 ∨ p.1 = 6 + 2 * j ∨ p.1 = 7 + 2 * j) :
      (m.foldr (fun p e => pw (atE j p.1) p.2 * e) (c 1)).val (zZ d α s t) =
        data.evA m (ext α) := by
    induction m with
    | nil => simp [Data.evA]
    | cons p m ih =>
      rw [List.foldr_cons, val_mul, val_pw, ih fun p hp => hm p (List.mem_cons_of_mem _ hp),
        atE_val h d hj e (hm p List.mem_cons_self)]
      simp [Data.evA]
  rw [numE, val_bal, List.map_map]
  refine congrArg _ (List.map_congr_left fun m h => ?_)
  rw [Function.comp_apply, val_mul, val_xPoly, hm _ (hl m h), show zZ d α s t 9 = d from rfl, hc]

/-- **One term of the data.** -/
theorem tval_eq (h : ∀ i, 0 < α i) (d : ℂ) {k : ℕ} (hk : k < 9) {j : ℕ} {s t p q : Bool}
    (e : kd k = (j, (s, t), p, q)) : data.tval (data.tm k) d (ext α) =
      (yNum s t p q).val (zZ d α s t) * ((fhU (α 3 + fhDel s t α) α : ℝ) : ℂ) ^ (-d / 2) *
        (Real.exp (-fhE p q (α 3 + fhDel s t α) α) : ℂ) := by
  obtain ⟨hj, hb⟩ : j < 4 ∧ bts.getD j default = (s, t) := by
    interval_cases k <;> cases e <;> exact ⟨Nat.le_of_ble_eq_true rfl, rfl⟩
  have g : ((data.tm k).u, (data.tm k).ex) = _ :=
    (getD_map (fun X : Term => (X.u, X.ex)) data.terms k ⟨0, [], []⟩).symm.trans
      (congrArg (·.getD k (0, [])) geoT)
  simp only [List.getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some, e] at g
  obtain ⟨gu, gx⟩ := Prod.mk.inj g
  have c := numOK_all k hk
  simp only [numOK, e, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, or_assoc] at c
  have cv := exZ_val c.2 (zZ d α s t)
  rw [val_sub, sub_eq_zero, numE_val h d hj hb _ c.1] at cv
  obtain ⟨v0, v1, -, -⟩ := geo_val h hj hb
  rw [Data.tval, cv, gu, v0, gx, Complex.ofReal_exp]
  obtain ⟨g1, g2, g3, g4, g5, g6, o⟩ := block_val α
  have o : ev (data.p 22) (ext α) = 1 := (ev_p 22 _).trans o
  congr 2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v1, fhE]
  cases p <;> cases q <;> simp [g1, g2, g3, g4, g5, g6, o] <;> ring

theorem pre_eq (α : Fin 6 → ℝ) :
    (∏ i : Fin 6, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) = fhPre α := by
  rw [geoN]; simp [fhPre, fhNu, Fin.prod_univ_succ]

/-- **The bare term of the data is the unsubtracted density `fhBare`**, up to `d - 2` and `2`. -/
theorem bare_eq (d : ℂ) (h : ∀ i, 0 < α i) :
    (d - 2) * ((∏ i : Fin 6, (α i : ℂ) ^ (data.nu.getD i 0 - 1)) *
      data.tval (data.tm 0) d (ext α)) = 2 * fhBare d α := by
  rw [pre_eq, tval_eq h d (k := 0) (by norm_num) rfl, val_yNum, zP_zZ, zM_zZ,
    fhBare_eq_termUv d h, show zZ d α true true 9 = d from rfl]
  simp only [fhTermUv, fhShape, fhNumUv, FHUv.hasA, FHUv.hasB, Bool.not_false]
  ring

theorem fhShape_swap (d : ℂ) (b : ℝ) (α : Fin 6 → ℝ) (n : Bool → Bool → ℂ) :
    fhShape d b (fhSwap α) n = fhShape d b α fun p q => n q p := by
  have u : fhU b (fhSwap α) = fhU b α := by
    simp only [fhU, fhSwap, Matrix.cons_val]; ring
  have e (p q) : fhE p q b (fhSwap α) = fhE q p b α := by
    cases p <;> cases q <;> simp [fhE, fhSwap] <;> ring
  have p : fhPre (fhSwap α) = fhPre α := by
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, fhPre, Fin.prod_univ_succ, fhNu, fhSwap]
    ring
  simp only [fhShape, u, e, p]; ring

/-- **The data of f3h are the density `fhSharp`**, up to the factor `d - 2` and the scale `2`. -/
theorem dens_eq (d : ℂ) (h : ∀ i, 0 < α i) :
    (d - 2) * data.dens d α = 2 * fhSharp d α := by
  have hl : data.terms.length = 9 := by simpa using congrArg List.length geoT
  have ht : data.terms = (List.range 9).map data.tm := by
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, Data.tm, List.getD, List.getElem?_eq_getElem h1,
      Option.getD_some]
  have e2 (s t) : zZ d α s t 9 = d ∧ zZ d α s t 6 = fhDel true false α ∧
      zZ d α s t 7 = fhDel false true α := ⟨rfl, rfl, rfl⟩
  have s1 : fhDel true false (fhSwap α) = fhDel false true α := by simp [fhDel, fhSwap]
  have s2 : fhPtC (fhSwap α) = (fhPtC α).swap := by simp [fhPtC, fhPt, fhSwap, FHPt.swap]
  have s3 (b) : fhM d b (fhSwap α) = fhM d b α := rfl
  have s4 : fhSwap α 3 = α 3 := rfl
  have d0 : fhDel false false α = 0 := by simp [fhDel]
  have d2 : fhDel true true α = fhDel true false α + fhDel false true α := by simp [fhDel]
  have z (v M) : fhNumUv .one true false d v M = 0 ∧ fhNumUv .one false true d v M = 0 ∧
      fhNumUv .one false false d v M = 0 ∧ fhNumUv .a true false d v M = 0 ∧
      fhNumUv .a false false d v M = 0 ∧ fhNumUv .b false true d v M = 0 ∧
      fhNumUv .b false false d v M = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [Data.dens, pre_eq, ht, List.map_map, fhSharp, fhBare_eq_termUv d h, fhSoft_eq, fhSoft_eq]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Function.comp_apply]
  rw [tval_eq h d (k := 0) (by norm_num) rfl, tval_eq h d (k := 1) (by norm_num) rfl,
    tval_eq h d (k := 2) (by norm_num) rfl, tval_eq h d (k := 3) (by norm_num) rfl,
    tval_eq h d (k := 4) (by norm_num) rfl, tval_eq h d (k := 5) (by norm_num) rfl,
    tval_eq h d (k := 6) (by norm_num) rfl, tval_eq h d (k := 7) (by norm_num) rfl,
    tval_eq h d (k := 8) (by norm_num) rfl]
  simp only [val_yNum, zP_zZ, zM_zZ, e2, fhTermUv, fhTermC, fhTermD, fhTermCD, fhShape_swap, s1, s2,
    s3, s4, FHUv.hasA, FHUv.hasB, Bool.not_true, Bool.not_false, d0, add_zero, z, ite_true,
    Bool.false_eq_true, ite_false, Complex.ofReal_zero, ← Complex.ofReal_add, ← d2]
  simp only [fhShape, z, ite_true, Bool.false_eq_true, ite_false]
  ring

end QED.ThreeLoopE.SetEF3h.R
