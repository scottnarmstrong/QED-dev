/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Target
public import QED.FourLoop.SetOneD.Num.WordExist

/-!
# Reductions of the words

The labels of the function `H` of a word have the lines of one of the 44 sectors, but all scalar
products as numerators. `WordData.redOK` is the finite check that expresses the scalar products by
the variables of the sector. `WordData.reduction` turns a checked reduction (`checkT`) into the
statement that a polynomial times the part of the word at the momentum `s` is a combination of
values of labels of the 44 sectors.
-/

@[expose] public section

open Matrix Set QED.DimReg QED.DimReg.GaussCert QED.DimReg.DilVal
open QED.Algebra.CompactCert QED.ThreeLoopE.ThmR
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.FourLoop.QuenchedLoop.Num

namespace Rel

/-! ### From the scalar products to their doubles -/

/-- The factor of a variable: `1` for a line and `2` for a numerator. -/
noncomputable def dbl (N b : ℕ) : ℝ := if b < N then 1 else 2

theorem dbl_aux (a b c e : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable e] :
    ((((if a then 2 else 0) * (if b then 1 else 0) +
        (if e then 1 else 0) * (if c then 2 else 0) : ℤ) : ℝ) / 2) =
      2 * (((if a ∧ b then (1 : ℝ) else 0) + if e ∧ c then 1 else 0) / 2) := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases e <;> simp_all
  norm_num

/-- The doubled scalar products in terms of the scalar products. -/
theorem change_ofSec (S : Sector) (t : ℝ) :
    GaussForm.Change (secForm S t) (toForm S) (lineEmb S) (lineEmb S) 1
      (fun b c => if c = b then dbl S.lines.length b else 0) (fun _ => 0) fun _ => 0 := by
  refine ⟨fun j => one_apply_ne (Fin.castSucc_lt_last j).ne', by simp, ?_, fun b => ?_,
    fun b => ?_, fun i b => ?_, fun _ => rfl, fun _ => rfl⟩
  · have : loopBlock (1 : Matrix (Fin (S.loops + 1)) (Fin (S.loops + 1)) ℝ) = 1 := by
      ext i j
      simp [loopBlock, one_apply]
    rw [this, det_one, abs_one]
  · rw [transpose_one, Matrix.one_mul, Matrix.mul_one, zero_smul, add_zero]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ext i j
    have h3 : (secForm S t).B b i j = (((toSec S).var b).mat i j : ℝ) / 2 := rfl
    rw [Matrix.smul_apply, h3, smul_eq_mul]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) b
    · rw [Fin.val_castAdd, toSec_line, dbl, ite_eq_left k.2]
      simp only [toForm, Fin.addCases_left, of_apply, Var.mat]
      push_cast
      ring
    · rw [Fin.val_natAdd, toSec_dot, dbl, ite_eq_right (by omega)]
      simp only [toForm, Fin.addCases_right, of_apply, Var.mat, getD_unitV i.2, getD_unitV j.2]
      exact dbl_aux _ _ _ _
  · rw [add_zero]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h3 : (secForm S t).m b = ((toSec S).var b).a + ((toSec S).var b).b * t := rfl
    rw [h3]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) b
    · rw [Fin.val_castAdd, toSec_line, dbl, ite_eq_left k.2]
      simp [toForm]
    · rw [Fin.val_natAdd, toSec_dot]
      simp [toForm]
  · have h1 : ((lineEmb S i : Fin _) : ℕ) < S.lines.length := i.2
    rw [dbl, ite_eq_left h1]

/-- The labels of a sector have values also with the doubled scalar products. -/
theorem fine_of_sector {P : Prob} {k : ℕ} {S : Sector} (h : P.sec k = toSec S)
    (hL : S.loops = P.L) {d t : ℝ} (hd : 0 < d) {D : ℤ} {A : List (List ℤ)}
    (h₀ : (toSec S).ok S.loops D A = true) (ht : 0 ≤ t) (hs : 0 ≤ P.sq t)
    (hv : (toForm S).Valued (lineEmb S) d (P.sq t)) : P.Fine d t k := by
  have hl : (secForm S t).Lines (lineEmb S) (P.sq t) := Sec.lines_of_ok h₀ ht hs
  have hl' : (toForm S).Lines (lineEmb S) (P.sq t) :=
    (change_toSec S t).lines hl (Sector.toForm_symm S) fun i => by
      have h1 := (change_toSec S t).face i
      obtain ⟨u, h2, h3⟩ := hl.line i
      refine ⟨u, ?_, h3⟩
      rw [← h2]
      have h4 := (change_toSec S t).form (lineEmb S i)
      rw [h4, transpose_one, Matrix.one_mul, Matrix.mul_one, zero_smul, add_zero]
      simp only [h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hv' : (secForm S t).Valued (lineEmb S) d (P.sq t) :=
    (change_ofSec S t).valued hd hl' hv
  rw [Prob.Fine]
  generalize P.sq t = σ at *
  generalize P.L = L at *
  subst hL
  generalize P.sec k = Q at *
  subst h
  exact ⟨hl, hv'⟩

/-- **The value of a label** from the digits of a number. -/
theorem val_eq_label {P : Prob} {k κ : ℕ} {l : Label} (h : P.sec k = toSec l.sector)
    (hL : l.sector.loops = P.L) (hn : l.num.length = l.sector.dots.length)
    (h1 : ∀ i < l.sector.lines.length, 7 ≤ dgt κ i ∧ dgt κ i = l.den.getD i 0 + 6)
    (h2 : ∀ j < l.sector.dots.length, dgt κ (l.sector.lines.length + j) + l.num.getD j 0 = 6)
    {d t : ℝ} (hd : 0 < d) (hF : P.Fine d t k) :
    P.val d t k (idx _ κ) = ((2 ^ deg l * l.val d (P.sq t) : ℝ) : ℂ) := by
  rw [Prob.val]
  rw [Prob.Fine] at hF
  generalize P.L = L at *
  subst hL
  generalize P.sec k = Q at *
  subst h
  rw [← val_eq_form (l := l) (t := t) (fun i hi => by have := h1 i hi; omega) hn hd hF.1 hF.2]
  congr 1
  funext b
  refine Fin.addCases (fun k => ?_) (fun k => ?_) b
  · refine Eq.trans ?_ (pow_line' l k).symm
    have h3 := h1 k k.2
    have h4 : idx _ κ (Fin.castAdd (toSec l.sector).M k) = (dgt κ k : ℤ) - 6 := rfl
    refine h4.trans ?_
    omega
  · refine Eq.trans ?_ (pow_dot l k).symm
    have h3 := h2 k k.2
    have h4 : idx _ κ (Fin.natAdd (toSec l.sector).N k) =
      (dgt κ (l.sector.lines.length + k) : ℤ) - 6 := rfl
    refine h4.trans ?_
    omega

/-- The problem of the 44 sectors with one more sector, which can have more variables. -/
def more (S : Sector) : Prob := ⟨3, 0, 1, prob.secs ++ [toSec S]⟩

theorem more_sec {S : Sector} {k : ℕ} (hk : k < 44) : (more S).sec k = prob.sec k := by
  have h : k < prob.secs.length := hk
  simp only [Prob.sec, more, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left h]

theorem more_last {S : Sector} : (more S).sec 44 = toSec S := by
  have h : prob.secs.length = 44 := rfl
  simp only [Prob.sec, more, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right h.le, h]
  rfl

theorem more_sq {S : Sector} {t : ℝ} : (more S).sq t = t := by simp [Prob.sq, more]

theorem prodVal_more {S : Sector} {d t : ℝ} {κ : ℕ} (hκ : κ / 16 ^ 9 < 44) (ls : List Lin) :
    prodVal (more S) d t ls κ = prodVal prob d t ls κ := by
  have key : ∀ Q Q' : Sec, Q = Q' →
      (Q.form 3 t).polyVal Q.lines d (prob.sq t) (idx _ κ)
          (ls.map fun ℓ => ℓ.poly prob t _).prod =
        (Q'.form 3 t).polyVal Q'.lines d (prob.sq t) (idx _ κ)
          (ls.map fun ℓ => ℓ.poly prob t _).prod := by
    rintro Q _ rfl
    rfl
  exact key _ _ (more_sec hκ)

theorem fine_more {S : Sector} {d t : ℝ} {k : ℕ} (hk : k < 44) (h : prob.Fine d t k) :
    (more S).Fine d t k := by
  have key : ∀ Q Q' : Sec, Q = Q' →
      ((Q'.form 3 t).Lines Q'.lines (prob.sq t) ∧ (Q'.form 3 t).Valued Q'.lines d (prob.sq t)) →
        (Q.form 3 t).Lines Q.lines (prob.sq t) ∧
          (Q.form 3 t).Valued Q.lines d (prob.sq t) := by
    rintro Q _ rfl h
    exact h
  exact key _ _ (more_sec hk) h

end Rel

/-! ### Words -/

namespace WordData

open Rel

variable (W : WordData)

/-- The number whose digits are the powers of a label of the word, raised by `6`. -/
def numKey (num : List ℕ) : ℕ :=
  (W.den.map (· + 6) ++ num.map (6 - ·)).foldr (fun x r => x + 16 * r) 0

/-- A coefficient as a list of monomials in `d` and `s`, times `c`. -/
def monos (c : ℤ) (p : Sparse) : List (ℕ × ℕ × ℤ) :=
  p.map fun m => (m.2.count 10, m.2.count 9, m.1 * c)

/-- The left side of the reduction: `16` times the coefficients of `H`, and the scalar products as
linear forms. -/
noncomputable def redTerms (r : Route) : List Tgt :=
  W.H.map fun t => (monos (2 ^ (4 - t.1.sum)) t.2, powers (W.numKey t.1) r.es 0)

/-- **The finite check** of the scalar products: `r` is the change from the sector of the word to
one of the 44 sectors, and `κ` the label with the lines of the word and without numerators. -/
noncomputable def redOK (r : Route) (κ : ℕ) : Bool :=
  r.ok (more W.loop) && decide (r.k = 44) && decide (r.k' < 44) && decide (κ / 16 ^ 9 = r.k') &&
    decide (W.loop.loops = 3) &&
    ((List.range (prob.sec r.k').M).all fun i => decide (dgt κ ((prob.sec r.k').N + i) = 6)) &&
    W.H.all fun t => decide (t.1.length = W.loop.dots.length) && decide (t.1.sum ≤ 4) &&
      (t.2.all fun m => m.2.all fun i => decide (i = 9 ∨ i = 10)) &&
      ((List.range W.loop.lines.length).all fun i => decide (7 ≤ dgt (W.numKey t.1) i) &&
        decide (dgt (W.numKey t.1) i = W.den.getD i 0 + 6)) &&
      ((List.range W.loop.dots.length).all fun j =>
        decide (dgt (W.numKey t.1) (W.loop.lines.length + j) + t.1.getD j 0 = 6)) &&
      fits (W.numKey t.1) κ r.es 0

theorem evL_monos {c : ℤ} {p : Sparse} (h : ∀ m ∈ p, ∀ i ∈ m.2, i = 9 ∨ i = 10) (d s : ℝ) :
    evL (monos c p) d s = c * coefAt p d s := by
  have h1 : ∀ v : List ℕ, (∀ i ∈ v, i = 9 ∨ i = 10) →
      (v.map fun i => if i = 9 then s else if i = 10 then d else 0).prod =
        d ^ v.count 10 * s ^ v.count 9 := by
    intro v hv
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.map_cons, List.prod_cons, ih fun j hj => hv j (List.mem_cons_of_mem _ hj)]
      rcases hv i List.mem_cons_self with rfl | rfl
      · simp [pow_succ]; ring
      · simp [pow_succ]; ring
  induction p with
  | nil => simp [monos, coefAt, Sparse.val]
  | cons m p ih =>
    have h2 := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
    have h3 := h1 m.2 (h m List.mem_cons_self)
    have e1 : monos c (m :: p) = (m.2.count 10, m.2.count 9, m.1 * c) :: monos c p := rfl
    have e2 : coefAt (m :: p) d s = m.1 * (m.2.map fun i =>
        if i = 9 then s else if i = 10 then d else 0).prod + coefAt p d s := by
      simp [coefAt, Sparse.val]
    rw [e1, evL_cons, h2, e2, h3]
    push_cast
    ring

theorem sum_eq_deg {l : Label} (h : l.num.length = l.sector.dots.length) : l.num.sum = deg l := by
  rw [deg, ← h]
  generalize l.num = v
  induction v with
  | nil => simp
  | cons a v ih =>
    rw [List.sum_cons, ih]
    exact (Fin.sum_univ_succ (n := v.length) fun k => (a :: v).getD k 0).symm

variable {W} in
/-- **The value of a label of the word** as a product of linear forms, applied to the label `κ` of
one of the 44 sectors. -/
theorem term_eq {r : Route} {κ : ℕ} (h : W.redOK r κ = true) {d s : ℝ} (hd : 0 < d)
    (hF : (more W.loop).Fine d s 44) (hF' : prob.Fine d s r.k') {t : List ℕ × Sparse}
    (ht : t ∈ W.H) : prodVal prob d s (powers (W.numKey t.1) r.es 0) κ =
      ((2 ^ t.1.sum * (W.labelAt t.1).val d s : ℝ) : ℂ) := by
  simp only [redOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨⟨⟨⟨⟨h8, -⟩, -⟩, h9⟩, h10⟩, h11⟩ := h7 t ht
  have e1 := more_sec (S := W.loop) h3
  have e2 := val_eq_label (P := more W.loop) (k := 44) (κ := W.numKey t.1) (l := W.labelAt t.1)
    more_last h5 h8 h9 h10 hd hF
  rw [more_sq, ← sum_eq_deg (l := W.labelAt t.1) h8] at e2
  rw [← prodVal_more (S := W.loop) (h4 ▸ h3),
    ← Route.relation_idx h1 hd (h2 ▸ hF) (fine_more h3 hF') h4 (by rw [e1]; exact h6)
      (fits_iff h11), h2]
  exact e2

/-- The part of the word at the momentum `s`: the function `H`. -/
noncomputable def top : Comb := W.H.map fun t => (fun d s => coefAt t.2 d s, ⟨W.labelAt t.1, false⟩)

variable {W} in
/-- **A checked reduction of a word**: `16 q` times the function `H` is the combination `E` of
values of labels of the 44 sectors. -/
theorem reduction {r : Route} {κ : ℕ} (h : W.redOK r κ = true) {D₀ : ℤ} {A₀ : List (List ℤ)}
    (h₀ : (toSec W.loop).ok W.loop.loops D₀ A₀ = true) {j : ℕ} (hj : j < sectors.length)
    (hG : prob.Fams j) (h₁ : W.loop.likeOK (sectors.getD j ⟨0, [], []⟩) = true) {B D A : ℕ}
    {T : T} {q : List (ℕ × ℕ × ℤ)} {E : List (ℕ × List (ℕ × ℕ × ℤ))} {l : List (Stp prob)}
    (hE : ∀ p ∈ E, Proper sectors p.1) (hc : checkT B D A T κ q (W.redTerms r) E l = true)
    {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    16 * evL q d s * W.top.val d s = (combOf sectors false E).val d s := by
  have hP := prob_good hd hs
  have h' := h
  simp only [redOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h'
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, h3⟩, -⟩, h5⟩, -⟩, h7⟩ := h'
  have hF : (more W.loop).Fine d s 44 := by
    refine fine_of_sector more_last h5 hP.pos h₀ hs.le (by rw [more_sq]; exact hs.le) ?_
    rw [more_sq]
    exact Sector.valued_of_fams hj hG h₁ (irr_of_mem hd) (.inl hs)
  have h1 := checkT_sound hP hc
  have h2 : ((W.redTerms r).map fun p => evL p.1 (d : ℂ) (s : ℂ) * prodVal prob d s p.2 κ).sum =
      ((16 * (W.H.map fun t => coefAt t.2 d s * (W.labelAt t.1).val d s).sum : ℝ) : ℂ) := by
    rw [redTerms, List.map_map, ← List.sum_map_mul_left, ← WordData.ofReal_list_sum]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    have h8 := h7 t ht
    have h9 : (2 : ℝ) ^ (4 - t.1.sum) * 2 ^ t.1.sum = 16 := by
      rw [← pow_add, Nat.sub_add_cancel h8.1.1.1.1.2]; norm_num
    simp only [Function.comp_apply]
    rw [term_eq h hP.pos hF (hP.fine _ h3) ht, evL_cast, evL_monos h8.1.1.1.2,
      ← Complex.ofReal_mul]
    congr 1
    push_cast
    linear_combination coefAt t.2 d s * (W.labelAt t.1).val d s * h9
  have h4 : (E.map fun p => evL p.2 (d : ℂ) (s : ℂ) * prob.value d s p.1).sum =
      (((E.map fun p => evL p.2 d s * 2 ^ deg (unpack sectors p.1) *
        (unpack sectors p.1).val d s).sum : ℝ) : ℂ) := by
    rw [← WordData.ofReal_list_sum]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    rw [value_eq same_sectors (hE p hp) hP.pos (hP.fine _ (hE p hp).1), prob_sq, evL_cast]
    push_cast
    ring
  rw [h2, h4, evL_cast, ← Complex.ofReal_mul, Complex.ofReal_inj] at h1
  have h10 : W.top.val d s = (W.H.map fun t => coefAt t.2 d s * (W.labelAt t.1).val d s).sum /
      loopGamma d ^ 3 := by
    rw [Comb.val, top, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, Point.val, labelAt, h5]
    simp only [Bool.false_eq_true, ite_false]
    ring
  have h11 : (combOf sectors false E).val d s = (E.map fun p => evL p.2 d s *
      2 ^ deg (unpack sectors p.1) * (unpack sectors p.1).val d s).sum / loopGamma d ^ 3 := by
    rw [Comb.val, combOf, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have h4 : (unpack sectors p.1).sector.loops = 3 := (same_sectors.sec (hE p hp).1).2
    simp only [Function.comp_apply, Point.val]
    rw [h4]
    simp only [Bool.false_eq_true, ite_false]
    ring
  rw [h10, h11, ← h1]
  ring

end WordData

end QED.FourLoop.QuenchedLoop.Num
