/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordPoly
public import QED.FourLoop.SetOneD.Num.Statement
public import QED.DimReg.DilMerge
import QED.FourLoop.SetOneD.ElectronLinkProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Term 0 of a table from the data of a word

`table_dens`: if the data of a word pass the checks `shapeOK`, `expOK` and `numOK`, then the
density of term 0 of the table is the function `gauss` of the loop, at the sums of the parameters
that belong to the same line, times a polynomial in the variables `env`.
-/

@[expose] public section

open Matrix QED.DimReg QED.DimReg.DilVal QED.ThreeLoopE.ThmR QED.FourLoop.QuenchedLoop.Electron

namespace QED.FourLoop.QuenchedLoop.Num

open Sparse

noncomputable section

/-! ### Variables of a table with any number of parameters -/

/-- A list of parameters, extended by a number `c`. -/
def pad {n : ℕ} (c : ℝ) (x : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then x ⟨k, h⟩ else c

theorem ext_pad {n : ℕ} (a : Fin n → ℝ) (i : ℕ) :
    QED.ThreeLoopE.ThmR.ext a i = (pad 1 a i : ℂ) := by
  unfold QED.ThreeLoopE.ThmR.ext pad
  split <;> simp

theorem ev_pad {n : ℕ} (a : Fin n → ℝ) (p : Poly) :
    ev p (QED.ThreeLoopE.ThmR.ext a) = (val (pad 1 a) (ofPoly p) : ℂ) := by
  have h : QED.ThreeLoopE.ThmR.ext a = fun i => (pad 1 a (i + 0) : ℂ) :=
    funext fun i => ext_pad a i
  rw [h]
  induction p with
  | nil => simp [ev, ofPoly]
  | cons m p ih =>
    have e1 : ev (m :: p) (fun i => (pad 1 a (i + 0) : ℂ)) =
        (m.2 : ℂ) * evM m.1 (fun i => (pad 1 a (i + 0) : ℂ)) +
          ev p fun i => (pad 1 a (i + 0) : ℂ) := by simp [ev]
    have e2 : ofPoly (m :: p) = (m.2, expand 0 m.1) :: ofPoly p := rfl
    rw [e1, e2, ih, val_cons, evM_expand]
    push_cast
    rfl

/-! ### Positive polynomials -/

theorem val_pos {x : ℕ → ℝ} {p : Sparse} (h0 : p ≠ [])
    (h : ∀ m ∈ p, 0 < m.1 ∧ ∀ i ∈ m.2, 0 < x i) : 0 < val x p := by
  have h1 : ∀ m ∈ p, 0 < (m.1 : ℝ) * (m.2.map x).prod := fun m hm =>
    mul_pos (by exact_mod_cast (h m hm).1) (List.prod_pos fun r hr => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      exact (h m hm).2 i hi)
  exact List.sum_pos _ (fun r hr => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hr
    exact h1 m hm) (by simpa using h0)

/-! ### The polynomials of a coefficient -/

namespace WordData

variable {W : WordData} {S : Data}

theorem val_coeffD {e : ℕ → ℝ} {d : ℝ} (he : e 10 = d) : ∀ (c : List ℤ) (k : ℕ),
    (val e (coeffD c k) : ℂ) = (d : ℂ) ^ k * evC c d
  | [], k => by simp [coeffD, evC]
  | a :: c, k => by
    rw [coeffD, val_cons, evC, Complex.ofReal_add, val_coeffD he c (k + 1)]
    simp only [List.map_replicate, List.prod_replicate, he]
    push_cast
    ring

/-- The lines of the parameters. -/
def Maps (l : List ℕ) (n : ℕ) : Prop := ∀ j < l.length, l.getD j 0 < n

/-- The line of a parameter. -/
def toMap {l : List ℕ} {n : ℕ} (h : Maps l n) (j : Fin l.length) : Fin n := ⟨l.getD j 0, h j j.2⟩

theorem maps_of_all {l : List ℕ} {n : ℕ} (h : ∀ i ∈ l, i < n) : Maps l n := fun j hj => by
  rw [List.getD, List.getElem?_eq_getElem hj]
  exact h _ (List.getElem_mem hj)

/-- The parameter of a line is the sum of the parameters of the table that belong to it. -/
theorem val_split {n : ℕ} (h : Maps W.line n) (α : Fin W.line.length → ℝ) {x : ℕ → ℝ}
    (hx : ∀ j : Fin W.line.length, x j = α j) (i : ℕ) :
    val x (W.split i) = pad 0 (merge (toMap h) α) i := by
  have e : val x (W.split i) =
      ∑ j : Fin W.line.length, if W.line.getD j 0 = i then α j else 0 := by
    have h1 (g : ℕ → ℕ) : ∀ l : List ℕ, val x ((l.filter fun j => g j = i).map fun j => (1, [j])) =
        (l.map fun j => if g j = i then x j else 0).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
        by_cases h2 : g j = i
        · simp [h2, val_cons]
        · simp [h2]
    rw [split, h1, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map,
      List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ => by simp only [Function.comp_apply, hx]
  rw [e]
  unfold pad
  split
  · next hi =>
    rw [merge, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [toMap, Fin.ext_iff]
  · next hi =>
    refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
    have := h j j.2
    omega

theorem pad_bare (T : Sector) (x : Fin T.lines.length → ℝ) : T.Bare (pad 0 x) := fun k _ => by
  rw [pad, dite_eq_right (by omega)]

/-! ### The checks -/

theorem loops_le (h : W.shapeOK = true) : W.loop.loops ≤ 3 := by
  simp only [shapeOK, Sector.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1

/-- **The determinant is positive.** -/
theorem det_pos (h : W.shapeOK = true) (hE : W.expOK S = true) {x : Fin W.loop.lines.length → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < val (pad 0 x) W.det ∧
      val (pad 0 x) W.det = (loopBlock (Label.form W.loop (pad 0 x))).det := by
  simp only [expOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hE
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h1⟩, h2⟩, h3⟩, -⟩, -⟩, -⟩, -⟩ := hE
  refine ⟨val_pos h2 fun m hm => ⟨(h1 m hm).1, fun i hi => ?_⟩, ?_⟩
  · rw [pad, dite_eq_left ((h1 m hm).2 i hi)]
    exact hx _
  · rw [← val_eq h3, Sector.val_det (loops_le h) (pad_bare _ x)]

theorem line_maps (hE : W.expOK S = true) : Maps W.line W.loop.lines.length := by
  simp only [expOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hE
  exact maps_of_all hE.1.1.1.1.1.1.1.2

/-- A linear function of the variables `env`, times the determinant. -/
theorem val_lift (h : W.shapeOK = true) (hE : W.expOK S = true) {x : Fin W.loop.lines.length → ℝ}
    (hx : ∀ i, 0 < x i) (d s : ℝ) {A : Sparse}
    (hA : ∀ m ∈ A, m.2 = [] ∨ ∃ v, m.2 = [v] ∧ (v ≤ 8 ∨ v = 11)) :
    val (pad 0 x) (W.lift A) =
      val (pad 0 x) W.det * val (env (Label.form W.loop (pad 0 x)) d s) A := by
  obtain ⟨h1, h2⟩ := det_pos h hE hx
  induction A with
  | nil => simp [lift]
  | cons m A ih =>
    have e : W.lift (m :: A) = (match m.2 with
      | [] => scale m.1 [] W.det
      | v :: _ => scale m.1 [] (W.loop.envX W.det v)) ++ W.lift A := rfl
    rw [e, val_append, ih fun m' hm => hA m' (List.mem_cons_of_mem _ hm), val_cons]
    rcases hA m List.mem_cons_self with h3 | ⟨v, h3, hv⟩
    · simp only [h3, val_scale, List.map_nil, List.prod_nil]
      ring
    · simp only [h3, val_scale, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons]
      rw [Sector.val_envX (loops_le h) (pad_bare _ x) (h2 ▸ h1.ne') h2 d s hv, ← h2]
      ring

/-- A polynomial in the variables without `y`, for the parameters of the table. -/
theorem val_subst_split (hE : W.expOK S = true) (α : Fin W.line.length → ℝ) (y : ℝ) (p : Sparse) :
    val (pad 1 (Fan.point α y)) (subst W.split p) =
      val (pad 0 (merge (toMap (line_maps hE)) α)) p := by
  rw [val_subst]
  congr 1
  funext i
  refine val_split (line_maps hE) α (fun j => ?_) i
  rw [pad, dite_eq_left (by omega)]
  exact Fin.snoc_castSucc (α := fun _ => ℝ) y α j

/-! ### The numerator -/

/-- The variables of a table for the parameters `α` and the momentum `y`. -/
theorem val_table (hE : W.expOK S = true) (α : Fin W.line.length → ℝ) (y : ℝ) {p : Poly}
    {q : Sparse} (h : same (subst W.split q) (ofPoly p) = true) :
    ev p (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) =
      (val (pad 0 (merge (toMap (line_maps hE)) α)) q : ℂ) := by
  rw [ev_pad, ← val_eq h, val_subst_split hE]

theorem pad_last (α : Fin W.line.length → ℝ) (y : ℝ) :
    pad 1 (Fan.point α y) W.line.length = y := by
  rw [pad, dite_eq_left (by omega)]
  exact Fin.snoc_last (α := fun _ => ℝ) y α

theorem ofReal_list_sum {A : Type*} (l : List A) (f : A → ℝ) :
    (l.map fun m => (f m : ℂ)).sum = ((l.map f).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons m l ih => simp [ih]

/-- The checks of the atoms: the atoms that occur are the given linear functions, and the powers of
the atom for the external momentum are even. -/
def AtomsOK (W : WordData) (S : Data) : Prop :=
  ((List.range W.atom.length).all fun a => (W.atom.getD a []).isEmpty || W.atomOK S a) = true ∧
    ((S.tm 0).num.all fun m => m.2.all fun p =>
      if p.1 = W.y then decide (p.2 % 2 = 0) else !(W.atom.getD p.1 []).isEmpty) = true

/-- The identity between values that belongs to `numOK`. -/
def NumEq (W : WordData) (S : Data) : Prop := ∀ e : ℕ → ℝ,
  ((S.tm 0).num.map fun m => val e (W.numMon m)).sum =
    (W.H.map fun t => val e (slope (slope (W.labelPoly t)))).sum / 2

/-- The check of the numerator, as an identity between values. -/
theorem num_sum (hN : W.numOK S = true) : W.NumEq S := by
  intro e
  simp only [numOK, Bool.and_eq_true] at hN
  have h3 := total_eq hN.2 e
  rw [val_total, List.map_append, List.sum_append, List.map_map, List.map_map, val_nil] at h3
  have h4 (l : List (List ℤ × List (ℕ × ℕ))) :
      (l.map ((fun a => val e (Sum.elim (fun m => scale (-2) [] (W.numMon m))
        (fun t => slope (slope (W.labelPoly t))) a)) ∘ Sum.inl)).sum =
        -2 * (l.map fun m => val e (W.numMon m)).sum := by
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
      simp only [Function.comp_apply, Sum.elim_inl, val_scale, List.map_nil, List.prod_nil]
      push_cast
      ring
  rw [h4] at h3
  simp only [Function.comp_def, Sum.elim_inr] at h3
  linarith

theorem atomsOK_of_num (hN : W.numOK S = true) : W.AtomsOK S := by
  simp only [numOK, Bool.and_eq_true] at hN
  exact hN.1

section Table

variable (h : W.shapeOK = true) (hE : W.expOK S = true) (hA : W.AtomsOK S) (hN : W.NumEq S)
  {α : Fin W.line.length → ℝ} (hα : ∀ j, 0 < merge (toMap (line_maps hE)) α j) (y d : ℝ)

include hE in
/-- The powers of the atom for the external momentum. -/
theorem val_atom_y {n : ℕ} (hn : n % 2 = 0) (e : ℕ → ℝ) (he : e 9 = y ^ 2) :
    (ev (S.at W.y).1 (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) /
      ev (S.p (S.at W.y).2) (QED.ThreeLoopE.ThmR.ext (Fan.point α y))) ^ n =
    (val e (W.atomPow (W.y, n)) : ℂ) := by
  have hE' := hE
  simp only [expOK, Bool.and_eq_true] at hE'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, h2⟩, h3⟩, -⟩ := hE'
  have e1 : val e (W.atomPow (W.y, n)) = y ^ n := by
    rw [atomPow, ite_eq_left rfl, val_cons, List.map_replicate, List.prod_replicate, he, ← pow_mul,
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn), val_nil]
    simp
  have e2 : val (pad 1 (Fan.point α y)) [(1, [W.line.length])] = y := by
    rw [val_cons, val_nil, List.map_singleton, List.prod_singleton, pad_last]
    simp
  rw [e1, ev_pad, ev_pad, val_eq h2, val_eq h3, e2, val_one]
  simp

include h hα

/-- The powers of the other atoms. -/
theorem val_atom_ne {a n : ℕ} (hy : a ≠ W.y) (h7 : W.atomOK S a = true) :
    (ev (S.at a).1 (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) /
      ev (S.p (S.at a).2) (QED.ThreeLoopE.ThmR.ext (Fan.point α y))) ^ n =
    (val (env (Label.form W.loop (pad 0 (merge (toMap (line_maps hE)) α))) d (y ^ 2))
      (W.atomPow (a, n)) : ℂ) := by
  have hE' := hE
  simp only [expOK, Bool.and_eq_true] at hE'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, h1⟩, -⟩, -⟩, -⟩ := hE'
  simp only [atomOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h7
  obtain ⟨⟨h7, h8⟩, h9⟩ := h7
  have hA : ∀ m ∈ W.atom.getD a [], m.2 = [] ∨ ∃ v, m.2 = [v] ∧ (v ≤ 8 ∨ v = 11) := by
    intro m hm
    have := h8 m hm
    split at this
    · next e => exact .inl e
    · next v e => exact .inr ⟨v, e, by simpa using this⟩
    · cases this
  obtain ⟨u1, u2⟩ := det_pos h hE hα
  rw [h7, val_table hE α y h9, val_table hE α y h1, val_lift h hE hα d (y ^ 2) hA,
    ← Complex.ofReal_div, mul_div_cancel_left₀ _ u1.ne', atomPow, ite_eq_right hy, val_substMon,
    List.map_replicate, List.prod_replicate, Complex.ofReal_pow]

include hA

/-- The atoms of the table as functions of the variables `env`. -/
theorem val_atom {m : List ℤ × List (ℕ × ℕ)} (hm : m ∈ (S.tm 0).num) {p : ℕ × ℕ} (hp : p ∈ m.2) :
    (ev (S.at p.1).1 (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) /
      ev (S.p (S.at p.1).2) (QED.ThreeLoopE.ThmR.ext (Fan.point α y))) ^ p.2 =
    (val (env (Label.form W.loop (pad 0 (merge (toMap (line_maps hE)) α))) d (y ^ 2))
      (W.atomPow p) : ℂ) := by
  simp only [AtomsOK, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hA
  obtain ⟨h4, h5⟩ := hA
  have h5 := h5 m hm p hp
  obtain ⟨a, n⟩ := p
  by_cases hy : a = W.y
  · subst hy
    rw [ite_eq_left rfl, decide_eq_true_eq] at h5
    exact val_atom_y hE y h5 _ rfl
  · rw [ite_eq_right hy] at h5
    have h6 : a < W.atom.length := by
      by_contra h7
      simp [List.getD, List.getElem?_eq_none (not_lt.1 h7)] at h5
    exact val_atom_ne h hE hα y d hy ((h4 a h6).resolve_left (by simpa using h5))


include hN

/-- The numerator of term 0. -/
theorem val_num : ((S.tm 0).num.map fun m => evC m.1 d *
      S.evA m.2 (QED.ThreeLoopE.ThmR.ext (Fan.point α y))).sum =
    ((W.H.map fun t => val (env (Label.form W.loop (pad 0 (merge (toMap (line_maps hE)) α))) d
      (y ^ 2)) (slope (slope (W.labelPoly t)))).sum / 2 : ℝ) := by
  have h0 := fun m hm p hp => val_atom h hE hA hα y d (m := m) hm (p := p) hp
  have he : env (Label.form W.loop (pad 0 (merge (toMap (line_maps hE)) α))) d (y ^ 2) 10 = d :=
    rfl
  generalize env (Label.form W.loop (pad 0 (merge (toMap (line_maps hE)) α))) d (y ^ 2) = e
    at h0 he ⊢
  have h1 (m) (hm : m ∈ (S.tm 0).num) : evC m.1 d *
      S.evA m.2 (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) = (val e (W.numMon m) : ℂ) := by
    have h2 : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, p ∈ m.2) →
        S.evA l (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) =
          (val e (l.foldr (fun p r => mul (W.atomPow p) r) [(1, [])]) : ℂ) := by
      intro l
      induction l with
      | nil => intro _; simp [Data.evA, val_cons]
      | cons p l ih =>
        intro hl
        have e1 : S.evA (p :: l) (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) =
            (ev (S.at p.1).1 (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) /
              ev (S.p (S.at p.1).2) (QED.ThreeLoopE.ThmR.ext (Fan.point α y))) ^ p.2 *
              S.evA l (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) := by simp [Data.evA]
        rw [e1, ih fun q hq => hl q (List.mem_cons_of_mem _ hq),
          h0 m hm p (hl p List.mem_cons_self), List.foldr_cons, val_mul]
        push_cast
        rfl
    rw [h2 m.2 fun _ hp => hp, numMon, val_mul, Complex.ofReal_mul, val_coeffD he, pow_zero,
      one_mul]
  rw [List.map_congr_left h1, ofReal_list_sum, hN _]

omit hA hN in
/-- The exponent and the determinant of term 0. -/
theorem val_exp : ev (S.p (S.tm 0).u) (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) ^ (-(d : ℂ) / 2) *
      Complex.exp (-((S.tm 0).ex.map fun e =>
        ev (S.p e.1) (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) /
          ev (S.p e.2) (QED.ThreeLoopE.ThmR.ext (Fan.point α y))).sum) =
    (Label.gauss W.loop d (y ^ 2) (pad 0 (merge (toMap (line_maps hE)) α)) : ℂ) := by
  obtain ⟨u1, u2⟩ := det_pos h hE hα
  have hE' := hE
  simp only [expOK, Bool.and_eq_true] at hE'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, h1⟩, -⟩, -⟩, h4⟩ := hE'
  split at h4
  · next a b c k e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨⟨⟨h5, h6⟩, h7⟩, rfl⟩ := h4
    simp only [e, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have key (z : ℝ) : ((val (pad 0 (merge (toMap (line_maps hE)) α)) W.det ^ (-d / 2) *
        Real.exp z : ℝ) : ℂ) = (val (pad 0 (merge (toMap (line_maps hE)) α)) W.det : ℂ) ^
          (-(d : ℂ) / 2) * Complex.exp z := by
      rw [Complex.ofReal_mul, Complex.ofReal_cpow u1.le, Complex.ofReal_exp]
      push_cast
      rfl
    rw [val_table hE α y h1, ev_pad _ (S.p a), ev_pad _ (S.p b), ev_pad _ (S.p c), val_eq h5,
      val_eq h6, val_eq h7, val_scale, val_subst_split hE, val_subst_split hE,
      Sector.val_envX (loops_le h) (pad_bare _ _) (u2 ▸ u1.ne') u2 d (y ^ 2) (.inr rfl),
      Label.gauss_schur, ← u2, key, val_range]
    simp only [val_scale, val_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      pad_last, env]
    push_cast
    congr 2
    have u3 : ((val (pad 0 (merge (toMap (line_maps hE)) α)) W.det : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast u1.ne'
    field_simp
    ring
  · cases h4

/-- **The density of term 0 of the table.** -/
theorem table_dens : ((only S 0).dens d (Fan.point α y)).re =
    Label.gauss W.loop d (y ^ 2) (pad 0 (merge (toMap (line_maps hE)) α)) *
      ((W.H.map fun t => val (env (Label.form W.loop (pad 0 (merge (toMap (line_maps hE)) α))) d
        (y ^ 2)) (slope (slope (W.labelPoly t)))).sum / 2) := by
  have h1 : S.nu = List.replicate (W.line.length + 1) 1 := by
    have hE' := hE
    simp only [expOK, Bool.and_eq_true, decide_eq_true_eq] at hE'
    exact hE'.1.1.1.1.1.1.1.1
  have e : (only S 0).dens d (Fan.point α y) =
      (∏ i : Fin (W.line.length + 1), (Fan.point α y i : ℂ) ^ (S.nu.getD i 0 - 1)) *
        S.tval (S.tm 0) d (QED.ThreeLoopE.ThmR.ext (Fan.point α y)) := by
    simp only [Data.dens, only, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl
  have e1 : ∏ i : Fin (W.line.length + 1), (Fan.point α y i : ℂ) ^ (S.nu.getD i 0 - 1) = 1 :=
    Finset.prod_eq_one fun i _ => by
      rw [h1, List.getD, List.getElem?_eq_getElem (by simpa using Nat.le_of_lt_succ i.2),
        List.getElem_replicate]
      simp
  rw [e, e1, one_mul, Data.tval, val_num h hE hA hN hα y d, mul_assoc, val_exp h hE hα y d,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

end Table

end WordData

end

end QED.FourLoop.QuenchedLoop.Num
end
