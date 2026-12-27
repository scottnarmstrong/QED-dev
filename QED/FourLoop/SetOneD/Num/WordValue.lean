/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.WordRest
public import QED.FourLoop.SetOneD.Num.WordFast
public import QED.FourLoop.SetOneD.Num.OneTerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The integral of term 0 of a table as a combination of values of labels

`WordData.comb W` is the linear combination of labels for the data `W` of a word: the labels of the
function `H` at the momentum `s`, and those of `H 0` and `H' 0` at rest. `WordData.expands`: if the
checks of the data hold, term 0 of the table is integrable and the labels have values, then `s`
times the integral of term 0, divided by a factor `loopGamma d` for each loop momentum, is the
value of `W.comb`.
-/

@[expose] public section

open MeasureTheory Matrix QED.DimReg QED.DimReg.DilVal QED.FourLoop.QuenchedLoop.Electron
open QED.ThreeLoopE.ThmR (Data)
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Num

open Sparse

noncomputable section

/-- The density of the label has a value. -/
def Label.HasValue (l : Label) (d s : ℝ) : Prop := ∃ v, HasVal (fun x => (l.dens d s x : ℂ)) v

theorem Label.exists_re {l : Label} {d s : ℝ}
    (h : ∃ v, HasVal (fun x => (l.dens d s x : ℂ)) v) :
    ∃ v, HasVal (fun x => (l.dens d s x : ℂ)) v ∧ v.re = l.val d s :=
  ⟨h.choose, h.choose_spec, by rw [Label.val, dite_eq_left h]⟩

/-- A real function that is a combination of functions with values, and its integral. -/
theorem comb_re {β : Type*} {n : ℕ} {l : List β} {c : β → ℝ} {ρ : β → (Fin n → ℝ) → ℂ}
    {w : β → ℝ} (h : ∀ t ∈ l, ∃ v, HasVal (ρ t) v ∧ v.re = w t) :
    ∃ v, HasVal (fun x => (l.map fun t => (c t : ℂ) * ρ t x).sum) v ∧
      v.re = (l.map fun t => c t * w t).sum := by
  induction l with
  | nil => exact ⟨0, by simpa using HasVal.zero, by simp⟩
  | cons t l ih =>
    obtain ⟨v, h1, h2⟩ := h t List.mem_cons_self
    obtain ⟨v', h1', h2'⟩ := ih fun t' h' => h t' (List.mem_cons_of_mem _ h')
    refine ⟨c t * v + v', ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact (h1.const_mul _).add h1'
    · rw [Complex.add_re, Complex.re_ofReal_mul, h2, h2', List.map_cons, List.sum_cons]

/-- Every point with positive coordinates is a point `merge f x`, if `f` is surjective. -/
theorem exists_merge {n m : ℕ} {f : Fin n → Fin m} (hf : Function.Surjective f) {y : Fin m → ℝ}
    (hy : ∀ j, 0 < y j) : ∃ x, (∀ i, 0 < x i) ∧ merge f x = y := by
  have h1 (j : Fin m) : 0 < (Finset.univ.filter fun i => f i = j).card := by
    obtain ⟨i, hi⟩ := hf j
    exact Finset.card_pos.2 ⟨i, by simp [hi]⟩
  refine ⟨fun i => y (f i) / (Finset.univ.filter fun k => f k = f i).card, fun i =>
    div_pos (hy _) (Nat.cast_pos.2 (h1 _)), funext fun j => ?_⟩
  rw [merge, Finset.sum_congr rfl (g := fun _ => y j / (Finset.univ.filter fun k => f k = j).card)
    fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (h1 j).ne')

namespace WordData

variable {W : WordData} {S : Data} {d s : ℝ}

theorem den_pos (h : W.shapeOK = true) (i : Fin W.loop.lines.length) : 1 ≤ W.den.getD i 0 := by
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 : (i : ℕ) < W.den.length := by rw [h.1.1.1.2]; exact i.2
  rw [List.getD, List.getElem?_eq_getElem h1]
  exact h.1.1.2 _ (List.getElem_mem h1)

/-! ### The parameters of the table -/

/-- The powers of the lines are the numbers of parameters of the table. -/
theorem line_count (h : W.shapeOK = true) (hE : W.expOK S = true)
    (j : Fin W.loop.lines.length) :
    merge (toMap (line_maps hE)) (fun _ => 0 + 1) j = W.den.getD j 0 - 1 + 1 := by
  have h2 := den_pos h j
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  rw [Nat.sub_add_cancel h2, ← h.1.2 j j.2, merge, Finset.sum_filter]
  have e1 : ∀ l : List ℕ, (∑ i : Fin l.length, if l.getD i 0 = j then 0 + 1 else 0) =
      (l.filter fun i => i = (j : ℕ)).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.filter_cons]
      refine (Fin.sum_univ_succ (n := l.length) _).trans ?_
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, ih]
      by_cases ha : a = j <;> simp [ha, add_comm]
  rw [← e1]
  simp only [toMap, Fin.ext_iff]

theorem table_merge (h : W.shapeOK = true) (hE : W.expOK S = true) {α : Fin W.line.length → ℝ}
    (hα : ∀ i, 0 < α i) (j : Fin W.loop.lines.length) :
    0 < merge (toMap (line_maps hE)) α j := by
  refine Finset.sum_pos (fun i _ => hα i) ?_
  by_contra h1
  have h2 := line_count h hE j
  rw [merge, Finset.not_nonempty_iff_eq_empty.1 h1, Finset.sum_empty] at h2
  omega

/-! ### The parameters at rest -/

theorem rest_count (h : W.shapeOK = true) (hR : W.linesOK = true) {r : List ℕ}
    (hr : ((W.restDen r).all fun k => decide (1 ≤ k)) = true) (j : Fin W.rest.lines.length) :
    merge (joinMap hR) (fun i => W.den.getD i 0 - 1 + r.getD i 0 + 1) j =
      (W.restDen r).getD j 0 - 1 + 1 := by
  have h1 : (W.restDen r).getD j 0 = merge (joinMap hR)
      (fun i => W.den.getD i 0 - 1 + r.getD i 0 + 1) j := by
    rw [restDen, List.getD, List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_map,
      List.getElem_range, merge, Finset.sum_filter, ← List.map_coe_finRange_eq_range, List.map_map,
      ← List.ofFn_eq_map, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := den_pos h i
    simp only [Function.comp_apply, joinMap, Fin.ext_iff]
    split <;> omega
  have h3 : 1 ≤ (W.restDen r).getD j 0 := by
    simp only [List.all_eq_true, decide_eq_true_eq] at hr
    have h4 : (j : ℕ) < (W.restDen r).length := by simp [restDen]
    rw [List.getD, List.getElem?_eq_getElem h4]
    exact hr _ (List.getElem_mem h4)
  omega

theorem rest_surj (h : W.shapeOK = true) (hR : W.linesOK = true) {r : List ℕ}
    (hr : ((W.restDen r).all fun k => decide (1 ≤ k)) = true) :
    Function.Surjective (joinMap hR) := by
  intro j
  by_contra h1
  have h2 := rest_count h hR hr j
  rw [merge, Finset.filter_eq_empty_iff.2 fun i _ h3 => h1 ⟨i, h3⟩, Finset.sum_empty] at h2
  omega

/-- A label at rest in the parameters of the lines of the loop. -/
theorem rest_hasVal (h : W.shapeOK = true) (hE : W.expOK S = true) (hR : W.linesOK = true)
    {t : List ℕ × List ℕ × Sparse} (ht : W.termOK t = true) {v : ℂ}
    (hv : HasVal (fun y => ((W.restLabel t).dens d 0 y : ℂ)) v) :
    HasVal (fun x : Fin W.loop.lines.length → ℝ =>
      ((weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1 + t.1.getD i 0) x *
        W.restG t.2.1 d (merge (joinMap hR) x) : ℝ) : ℂ)) v := by
  have hr : ((W.restDen t.1).all fun k => decide (1 ≤ k)) = true := by
    simp only [termOK, Bool.and_eq_true] at ht
    exact ht.1.1.1.1.2
  have h1 : HasVal (fun y : Fin W.rest.lines.length → ℝ =>
      (weight (fun j : Fin W.rest.lines.length => (W.restDen t.1).getD j 0 - 1) y : ℂ) *
        (W.restG t.2.1 d y : ℂ)) v := by
    refine hv.congr fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := exists_merge (rest_surj h hR hr) (mem_orth.1 hy)
    obtain ⟨h2, h3⟩ := det_pos h hE hx
    rw [restLabel_dens h ht d _ (by rw [(rest_block hR x d).2.1, ← h3]; exact h2.ne'),
      Complex.ofReal_mul]
  refine (h1.merge (f := joinMap hR) (k := fun i => W.den.getD i 0 - 1 + t.1.getD i 0)
    (rest_count h hR hr)).congr fun x _ => ?_
  rw [Complex.ofReal_mul]

/-! ### The combination -/

/-- The coefficient of a term at rest. -/
def restCoef (W : WordData) (t : List ℕ × List ℕ × Sparse) (d : ℝ) : ℝ :=
  W.riseC t.1 * coefAt t.2.2 d 0

/-- **The combination of labels of a word**: `H s - H 0 - s H' 0`. -/
def comb (W : WordData) : Comb :=
  W.H.map (fun t => (fun d s => coefAt t.2 d s, ⟨W.labelAt t.1, false⟩)) ++
    W.H₀.map (fun t => (fun d _ => -W.restCoef t d, ⟨W.restLabel t, true⟩)) ++
    W.H₁.map (fun t => (fun d s => -(s * W.restCoef t d / (2 * d)), ⟨W.restLabel t, true⟩))

/-- All labels of the combination have values. -/
def Valued (W : WordData) (d s : ℝ) : Prop := (∀ t ∈ W.H, (W.labelAt t.1).HasValue d s) ∧
  (∀ t ∈ W.H₀, (W.restLabel t).HasValue d 0) ∧ ∀ t ∈ W.H₁, (W.restLabel t).HasValue d 0

/-- A sum of terms at rest has a value. -/
theorem restSum_val (h : W.shapeOK = true) (hE : W.expOK S = true) (hR : W.linesOK = true)
    {l : List (List ℕ × List ℕ × Sparse)} (hl : ∀ t ∈ l, W.termOK t = true)
    (hv : ∀ t ∈ l, (W.restLabel t).HasValue d 0) :
    ∃ v, HasVal (fun x => (W.restSum hR l d x : ℂ)) v ∧
      v.re = (l.map fun t => W.restCoef t d * (W.restLabel t).val d 0).sum := by
  obtain ⟨v, h1, h2⟩ := comb_re (c := fun t => W.restCoef t d)
    (w := fun t => (W.restLabel t).val d 0)
    fun t ht => by
      obtain ⟨v, h1, h2⟩ := Label.exists_re (hv t ht)
      exact ⟨v, rest_hasVal h hE hR (hl t ht) h1, h2⟩
  refine ⟨v, h1.congr fun x _ => ?_, h2⟩
  rw [restSum, ← ofReal_list_sum]
  simp only [restCoef, Complex.ofReal_mul]

/-- **The integral of term 0 as a combination of values.** -/
theorem integral_eq (h : W.shapeOK = true) (hE : W.expOK S = true) (hA : W.AtomsOK S)
    (hN : W.NumEq S) (hR : W.restOK = true) (h0 : W.ZeroEq) (h1 : W.SlopeEq) (hd : d ≠ 0)
    (hs : 0 < s)
    (hI : IntegrableOn (pieceAt (only S 0) d s) (posT W.line.length)) (hv : W.Valued d s) :
    s * tableInt W.line.length (only S 0) d s =
      (W.H.map fun t => coefAt t.2 d s * (W.labelAt t.1).val d s).sum -
        (W.H₀.map fun t => W.restCoef t d * (W.restLabel t).val d 0).sum -
        s / (2 * d) * (W.H₁.map fun t => W.restCoef t d * (W.restLabel t).val d 0).sum := by
  obtain ⟨hR0, hR1, hR2⟩ := rest_split hR
  obtain ⟨v, a1, a2⟩ := comb_re (n := W.loop.lines.length) (l := W.H)
    (c := fun t => coefAt t.2 d s)
    (ρ := fun t (x : Fin W.loop.lines.length → ℝ) => ((W.labelAt t.1).dens d s x : ℂ))
    (w := fun t => (W.labelAt t.1).val d s) fun t ht => Label.exists_re (hv.1 t ht)
  obtain ⟨v₀, b1, b2⟩ := restSum_val h hE hR0 hR1 hv.2.1
  obtain ⟨v₁, c1, c2⟩ := restSum_val h hE hR0 hR2 hv.2.2
  set G : (Fin W.loop.lines.length → ℝ) → ℝ := fun x =>
    W.core d x s - W.core d x 0 - s * W.core₁ d x 0 with hG
  have e1 : HasVal (fun x : Fin W.loop.lines.length → ℝ =>
      (weight (fun i : Fin W.loop.lines.length => W.den.getD i 0 - 1) x : ℂ) * (G x : ℂ))
      (v + ((-1 : ℝ) : ℂ) * v₀ + ((-(s / (2 * d)) : ℝ) : ℂ) * v₁) := by
    refine ((a1.add (b1.const_mul _)).add (c1.const_mul _)).congr fun x hx => ?_
    obtain ⟨u1, u2⟩ := det_pos h hE (mem_orth.1 hx)
    have k1 := core_labels (d := d) (s := s) h (x := x) (u2 ▸ u1.ne')
    have k2 := core_zero (d := d) h hR h0 x
    have k3 := core_slope (d := d) h hR h1 x
    have k4 : (W.H.map fun t => (coefAt t.2 d s : ℂ) * ((W.labelAt t.1).dens d s x : ℂ)).sum =
        ((W.H.map fun t => coefAt t.2 d s * (W.labelAt t.1).dens d s x).sum : ℝ) := by
      rw [← ofReal_list_sum]
      simp only [Complex.ofReal_mul]
    change (W.H.map fun t =>
      (coefAt t.2 d s : ℂ) * ((W.labelAt t.1).dens d s x : ℂ)).sum + _ + _ = _
    rw [k4, ← k1, ← k2, ← k3, hG]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
    field_simp
    ring
  have e2 := e1.merge (f := toMap (line_maps hE)) (k := fun _ => 0) (line_count h hE)
  have e3 : HasVal (fun α : Fin W.line.length → ℝ => ((s * pieceAt (only S 0) d s α : ℝ) : ℂ))
      (v + ((-1 : ℝ) : ℂ) * v₀ + ((-(s / (2 * d)) : ℝ) : ℂ) * v₁) := by
    refine e2.congr fun α hα => ?_
    rw [table_taylor h hE hA hN (table_merge h hE (mem_orth.1 hα)) hs]
    simp [weight, hG]
  have hp : posT W.line.length = orth (Fin W.line.length) := by
    ext x
    rw [mem_orth]
    rfl
  rw [hp] at hI
  have e4 := e3.unique (.of_integrableOn (hI.const_mul s).ofReal)
  have e5 := congrArg Complex.re e4
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul] at e5
  rw [tableInt, hp, ← e5, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, a2, b2, c2]
  ring

/-- **Term 0 of the table is the combination of the word**, from the identities between values. -/
theorem expands_of_eq (h : W.shapeOK = true) (hE : W.expOK S = true) (hA : W.AtomsOK S)
    (hN : W.NumEq S) (hR : W.restOK = true) (h0 : W.ZeroEq) (h1 : W.SlopeEq)
    (hI : ∀ d ∈ Dims, ∀ s, 0 < s → IntegrableOn (pieceAt (only S 0) d s) (posT W.line.length))
    (hv : ∀ d ∈ Dims, ∀ s, 0 < s → W.Valued d s) :
    Expands (fun d s => s * tableInt W.line.length (only S 0) d s / loopGamma d ^ W.loop.loops)
      W.comb := by
  intro d hd s hs
  have hd0 : d ≠ 0 := by have := hd.1; intro h; subst h; norm_num at this
  have hL : W.rest.loops = W.loop.loops := by
    have := (rest_split hR).1
    simp only [linesOK, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  have key {A : Type} (l : List A) (f : A → ℝ) (c : ℝ) :
      (l.map fun t => c * f t).sum = c * (l.map f).sum := List.sum_map_mul_left l f c
  dsimp only
  rw [integral_eq h hE hA hN hR h0 h1 hd0 hs (hI d hd s hs) (hv d hd s hs), Comb.val, comb,
    List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_map, List.map_map,
    List.map_map]
  set g := loopGamma d ^ W.loop.loops with hg
  let ev : (ℝ → ℝ → ℝ) × Point → ℝ := fun t => t.1 d s * t.2.val d s
  have e1 : (W.H.map (ev ∘ fun t : List ℕ × Sparse =>
      ((fun d s => coefAt t.2 d s : ℝ → ℝ → ℝ), (⟨W.labelAt t.1, false⟩ : Point)))).sum =
      g⁻¹ * (W.H.map fun t => coefAt t.2 d s * (W.labelAt t.1).val d s).sum := by
    rw [← key]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [ev, Function.comp_apply, Point.val, labelAt, Bool.false_eq_true, ite_false, ← hg]
    ring
  have e2 : (W.H₀.map (ev ∘ fun t : List ℕ × List ℕ × Sparse =>
      ((fun d _ => -W.restCoef t d : ℝ → ℝ → ℝ), (⟨W.restLabel t, true⟩ : Point)))).sum =
      -g⁻¹ * (W.H₀.map fun t => W.restCoef t d * (W.restLabel t).val d 0).sum := by
    rw [← key]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [ev, Function.comp_apply, Point.val, restLabel, ite_true, hL, ← hg]
    ring
  have e3 : (W.H₁.map (ev ∘ fun t : List ℕ × List ℕ × Sparse =>
      ((fun d s => -(s * W.restCoef t d / (2 * d)) : ℝ → ℝ → ℝ),
        (⟨W.restLabel t, true⟩ : Point)))).sum =
      -(g⁻¹ * (s / (2 * d))) *
        (W.H₁.map fun t => W.restCoef t d * (W.restLabel t).val d 0).sum := by
    rw [← key]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [ev, Function.comp_apply, Point.val, restLabel, ite_true, hL, ← hg]
    ring
  rw [e1, e2, e3]
  ring

/-- **Term 0 of the table is the combination of the word.** -/
theorem expands (h : W.shapeOK = true) (hE : W.expOK S = true) (hN : W.numOK S = true)
    (hR : W.restOK = true) (h0 : W.zeroOK = true) (h1 : W.slopeOK = true)
    (hI : ∀ d ∈ Dims, ∀ s, 0 < s → IntegrableOn (pieceAt (only S 0) d s) (posT W.line.length))
    (hv : ∀ d ∈ Dims, ∀ s, 0 < s → W.Valued d s) :
    Expands (fun d s => s * tableInt W.line.length (only S 0) d s / loopGamma d ^ W.loop.loops)
      W.comb :=
  expands_of_eq h hE (atomsOK_of_num hN) (num_sum hN) hR (fun e => sum_two h0 e)
    (fun e => sum_two h1 e) hI hv

end WordData

end

end QED.FourLoop.QuenchedLoop.Num
end
