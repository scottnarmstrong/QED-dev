/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerCheckProof
public import QED.FourLoop.SetOneD.Num.InnerForm
public import QED.FourLoop.SetOneD.Num.InnerSparse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A check that a subtraction term is a sum of weights times loops in the dimension `d`

The checks of `QED.FourLoop.SetOneD.InnerCheck` for the determinants, the exponent, the atoms, the
covariances and the means are used as they are. The dimension is one more variable, with the
number `9`, and the letter `2`. The tables of the loops, whose coefficients are polynomials in `d`,
are given separately, and the numerator is compared for all `d` at once.

`termForm_of_check` is the soundness of the checks.
-/

@[expose] public section

open QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ThreeLoopE.SetEGauss

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron
open Sparse
open QED.FourLoop.QuenchedLoop.Electron.TermData (letterVal val_isClear secondAt)

/-! ### The checks -/

section Check

/-- A polynomial in `d`, as a polynomial in the letter `2`. -/
def polyS : List ℤ → Sparse
  | [] => []
  | a :: c => (a, []) :: scale 1 [2] (polyS c)

/-- Eight times `pairCoeff`; the entries of `C` are twice the covariances, and the letter `2` is the
dimension. -/
def coeffS (C : Fin 9 → Fin 9 → Sparse) (M : Fin 9 → Sparse) :
    List (Fin 9 × Fin 9) → Sparse × Sparse × Sparse × Sparse
  | [] => ([(8, [])], [], [], [])
  | [p] => (scale 4 [2] (C p.1 p.2), scale 8 [] (mul (M p.1) (M p.2)), [], [])
  | [p, q] =>
      let a := scale 1 [2] (C p.1 p.2)
      let b := scale 1 [2] (C q.1 q.2)
      let a' := mul (M p.1) (M p.2)
      let b' := mul (M q.1) (M q.2)
      (scale 2 [] (mul a b) ++ scale 2 [2] (freeS C p q),
        scale 4 [] (mul a b' ++ mul a' b) ++ scale 4 [] (linkS C M p q),
        scale 8 [] (mul a' b'), [])
  | [p, q, s] =>
      let a := scale 1 [2] (C p.1 p.2)
      let b := scale 1 [2] (C q.1 q.2)
      let e := scale 1 [2] (C s.1 s.2)
      let a' := mul (M p.1) (M p.2)
      let b' := mul (M q.1) (M q.2)
      let e' := mul (M s.1) (M s.2)
      let f := scale 1 [2] (freeS C p q)
      let g := scale 1 [2] (freeS C p s)
      let h := scale 1 [2] (freeS C q s)
      (mul (mul a b) e ++ (mul f e ++ (mul g b ++ mul h a)) ++ scale 1 [2] (circleS C p q s),
        scale 2 [] (mul (mul a b) e' ++ (mul (mul a b') e ++ mul (mul a' b) e) ++
          (mul f e' ++ (mul g b' ++ mul h a')) ++
          (mul (linkS C M p q) e ++ (mul (linkS C M p s) b ++ mul (linkS C M q s) a)) ++
          (chainS C M p q s ++ (chainS C M q p s ++ chainS C M p s q))),
        scale 4 [] (mul (mul a b') e' ++ (mul (mul a' b) e' ++ mul (mul a' b') e) ++
          (mul (linkS C M p q) e' ++ (mul (linkS C M p s) b' ++ mul (linkS C M q s) a'))),
        scale 8 [] (mul (mul a' b') e'))
  | _ => ([], [], [], [])

variable (S : Data) (k : ℕ) (C : TermData) (Q : List Pairs)

/-- The polynomials of a table contain only its nine variables, and the letter `2` is `d`. -/
def shapeOK : Bool :=
  let f := fun p : Poly => p.all fun m => decide (m.1.length ≤ 9)
  S.P.all f && (S.atoms.all fun a => f a.1) &&
    decide ((C.letter 2).num = [(1, [9])] ∧ (C.letter 2).inn = 0 ∧ (C.letter 2).out = 0)

/-- The products of a loop contain only its lines. -/
def tabOK (P : LoopData × Pairs) : Bool := P.2.all fun r => decide (r.2.length ≤ 3) &&
  r.2.all fun p => decide ((p.1 : ℕ) < P.1.lines.length ∧ (p.2 : ℕ) < P.1.lines.length)

/-- One product in the table of a loop with the weight of the loop, in the letters. -/
def loopRow (P : LoopData × List ℤ × List (Fin 9 × Fin 9)) : Sparse :=
  mul P.1.weight (mul (polyS P.2.1) (secondAt 0 1 (coeffS P.1.covAt P.1.meanAt P.2.2)))

/-- A monomial of the numerator of the table in the letters. -/
def numMono (m : List ℤ × List (ℕ × ℕ)) : Sparse := mul (polyS m.1) (prodS C.atomPow m.2)

/-- The numerator, times 4, because the weights are polynomials in `d` with the denominators 2
and 4. -/
def numOK : Bool :=
  sameLong (S.tm k).num (fun m => scale 4 [] (numMono C m))
    ((C.loops.zip Q).flatMap fun P => P.2.map fun r => (P.1, r)) loopRow

end Check

/-! ### Values -/

noncomputable section

theorem val_polyS (x : ℕ → ℝ) : ∀ c, val x (polyS c) = polyAt c (x 2)
  | [] => by simp [polyS, polyAt]
  | a :: c => by
    rw [polyS, val_cons, val_scale, val_polyS x c, polyAt]
    simp

/-- Eight times the coefficients of the Gaussian means. -/
theorem val_coeff (x : ℕ → ℝ) {C : Fin 9 → Fin 9 → Sparse} {M : Fin 9 → Sparse}
    {c : Fin 9 → Fin 9 → ℝ} {m : Fin 9 → ℝ} (hc : ∀ i j, val x (C i j) = 2 * c i j)
    (hm : ∀ i, val x (M i) = m i) (P : List (Fin 9 × Fin 9)) :
    val x (coeffS C M P).1 = 8 * pairCoeff (x 2) c m P 0 ∧
      val x (coeffS C M P).2.1 = 8 * pairCoeff (x 2) c m P 1 ∧
      val x (coeffS C M P).2.2.1 = 8 * pairCoeff (x 2) c m P 2 ∧
      val x (coeffS C M P).2.2.2 = 8 * pairCoeff (x 2) c m P 3 := by
  match P with
  | [] => simp [coeffS, pairCoeff, val_cons]
  | [p] =>
    simp only [coeffS, pairCoeff, val_scale, val_mul, hc, hm, val_nil, List.map_nil, List.prod_nil,
      List.map_cons, List.prod_cons, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  | [p, q] =>
    simp only [coeffS, pairCoeff, freeS, linkS, linkFree, linkMean, val_append, val_scale, val_mul,
      hc, hm, val_nil, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  | [p, q, s] =>
    simp only [coeffS, pairCoeff, freeS, linkS, chainS, circleS, linkFree, linkMean, chain, circle,
      val_append, val_scale, val_mul, hc, hm, List.map_nil, List.prod_nil, List.map_cons,
      List.prod_cons, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring
  | _ :: _ :: _ :: _ :: _ => simp [coeffS, pairCoeff]

/-- The coefficients depend only on the covariances and the means of the lines that occur. -/
theorem pairCoeff_below (d : ℝ) {c c' : Fin 9 → Fin 9 → ℝ} {μ μ' : Fin 9 → ℝ} {m : ℕ}
    (hc : ∀ i j : Fin 9, (i : ℕ) < m → (j : ℕ) < m → c i j = c' i j)
    (hμ : ∀ i : Fin 9, (i : ℕ) < m → μ i = μ' i) {P : List (Fin 9 × Fin 9)} (hP : P.length ≤ 3)
    (h : ∀ p ∈ P, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m) : pairCoeff d c μ P = pairCoeff d c' μ' P := by
  match P with
  | [] => rfl
  | [p] =>
    obtain ⟨a1, a2⟩ := h p (by simp)
    simp only [pairCoeff, hc _ _ a1 a2, hμ _ a1, hμ _ a2]
  | [p, q] =>
    obtain ⟨a1, a2⟩ := h p (by simp)
    obtain ⟨b1, b2⟩ := h q (by simp)
    simp only [pairCoeff, linkFree, linkMean, hc _ _ a1 a2, hc _ _ a1 b1, hc _ _ a1 b2,
      hc _ _ a2 b1, hc _ _ a2 b2, hc _ _ b1 b2, hμ _ a1, hμ _ a2, hμ _ b1, hμ _ b2]
  | [p, q, s] =>
    obtain ⟨a1, a2⟩ := h p (by simp)
    obtain ⟨b1, b2⟩ := h q (by simp)
    obtain ⟨d1, d2⟩ := h s (by simp)
    simp only [pairCoeff, linkFree, linkMean, chain, circle, hc _ _ a1 a2, hc _ _ a1 b1,
      hc _ _ a1 b2, hc _ _ a1 d1, hc _ _ a1 d2, hc _ _ a2 b1, hc _ _ a2 b2, hc _ _ a2 d1,
      hc _ _ a2 d2, hc _ _ b1 b2, hc _ _ b1 d1, hc _ _ b1 d2, hc _ _ b2 d1, hc _ _ b2 d2,
      hc _ _ d1 d2, hc _ _ b1 a1, hc _ _ b2 a1, hc _ _ b1 a2, hc _ _ b2 a2, hc _ _ d1 a1,
      hc _ _ d2 a1, hc _ _ d1 a2, hc _ _ d2 a2, hc _ _ d1 b1, hc _ _ d1 b2, hc _ _ d2 b1,
      hc _ _ d2 b2, hμ _ a1, hμ _ a2, hμ _ b1, hμ _ b2, hμ _ d1, hμ _ d2]
  | _ :: _ :: _ :: _ :: _ => simp at hP; omega

theorem num_atoms (S : Data) (a : Fin 9 → ℝ) (d : ℝ) (n : List (List ℤ × List (ℕ × ℕ))) :
    (n.map fun m => evC m.1 d * S.evA m.2 (ThmR.ext a)).sum = ((n.map fun m => polyAt m.1 d *
      ((m.2.flatMap fun p => List.replicate p.2 p.1).map (atomVal S a)).prod).sum : ℝ) := by
  induction n with
  | nil => simp
  | cons m n ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, evC_real, evA_atoms]
    push_cast
    rfl

/-- The nine variables and the dimension. -/
def pointD (p : (ℝ × ℝ) × (Fin 6 → ℝ)) (y d : ℝ) (i : ℕ) : ℝ :=
  if i = 9 then d else point (nine p y) i

section Point

variable {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y d : ℝ}

theorem pointD_pos (hp : p ∈ allParams 6) (hy : 0 < y) (hd : 0 < d) (i : ℕ) :
    0 < pointD p y d i := by
  unfold pointD
  split
  · exact hd
  · exact TermData.point_pos hp hy i

theorem expand_prod (x x' : ℕ → ℝ) (h : ∀ i, i ≠ 9 → x i = x' i) :
    ∀ (m : List ℕ) (k : ℕ), m.length + k ≤ 9 →
      ((expand k m).map x).prod = ((expand k m).map x').prod
  | [], _, _ => by simp [expand]
  | e :: m, k, hk => by
    rw [List.length_cons] at hk
    rw [expand, List.map_append, List.prod_append, List.map_append, List.prod_append,
      expand_prod x x' h m (k + 1) (by omega), List.map_replicate, List.map_replicate,
      h k (by omega)]

/-- The polynomials of the table do not contain the dimension. -/
theorem val_point {q : Poly} (h : ∀ m ∈ q, m.1.length ≤ 9) :
    val (pointD p y d) (ofPoly q) = val (point (nine p y)) (ofPoly q) := by
  induction q with
  | nil => rfl
  | cons m q ih =>
    have e : ofPoly (m :: q) = (m.2, expand 0 m.1) :: ofPoly q := rfl
    rw [e, val_cons, val_cons, ih fun m hm => h m (List.mem_cons_of_mem _ hm),
      expand_prod (pointD p y d) (point (nine p y)) (fun i hi => ite_eq_right hi) m.1 0
        (h m List.mem_cons_self)]

end Point

theorem pointD_nine (p : (ℝ × ℝ) × (Fin 6 → ℝ)) (y d : ℝ) : pointD p y d 0 = p.1.1 ∧
    pointD p y d 1 = p.1.2 ∧ pointD p y d 2 = p.2 0 ∧ pointD p y d 3 = p.2 1 ∧
    pointD p y d 4 = p.2 2 ∧ pointD p y d 5 = p.2 3 ∧ pointD p y d 6 = p.2 4 ∧
    pointD p y d 7 = p.2 5 ∧ pointD p y d 8 = y ∧ pointD p y d 9 = d := by
  simp [pointD, point, nine]

/-! ### Soundness -/

/-- What connects the data of a loop with the loop `W.2` and its weight `W.1`, at the point `x`. -/
structure Fits (d : ℝ) (C : TermData) (x : ℕ → ℝ) (P : LoopData × Pairs) (W : ℝ × Loop) :
    Prop where
  word : P.1.word = W.2.word.map wide
  table : P.2 = W.2.table
  var : ∀ i, val x (P.1.var i) = massParam W.2.photon W.2.line i
  line : ∑ i, W.2.line i = val x (Sparse.total (List.range P.1.lines.length) P.1.lineSum)
  weight : 4 * W.1 * val x C.inn ^ P.1.deg = val x C.inn ^ (-d / 2) * val x P.1.full

variable {S : Data} {k : ℕ} {C : TermData} {Q : List Pairs}

section Sound

variable {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y d : ℝ} {x : ℕ → ℝ}

/-- The value of a loop with its weight. -/
theorem val_loopSum (hD : 0 < val x C.inn) (hU : 0 < val x C.out)
    (hr : (C.letter 0).inn = 0 ∧ (C.letter 0).out = 1) (hz : letterVal C x 1 = y ^ 2)
    (h2 : letterVal C x 2 = d) {P : LoopData × Pairs} {W : ℝ × Loop} (hf : Fits d C x P W)
    (h : C.loopOK P.1 = true) (ht : tabOK P = true) :
    (val x C.inn * val x C.out) ^ (-d / 2) *
      val (letterVal C x) (Sparse.total P.2 fun r => loopRow (P.1, r)) = 4 * (W.1 * (8 *
        Electron.second (massRate W.2.word W.2.photon W.2.line)
        (pairsCoeff d W.2.word W.2.table W.2.photon W.2.line) (y ^ 2))) ∧
    letterVal C x 0 = massRate W.2.word W.2.photon W.2.line := by
  simp only [TermData.loopOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  simp only [tabOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hd, hrad⟩, hlines⟩, hw⟩, -⟩ := h
  have hD' := hD.ne'
  have hU' := hU.ne'
  set β := massParam W.2.photon W.2.line with hβ
  have vU : gU (lineRow P.1.word) β = val x C.out := by
    rw [← val_detV P.1.word hf.var, val_eq hd]
  have hne : gU (lineRow P.1.word) β ≠ 0 := vU ▸ hU'
  have vr : letterVal C x 0 = rad (lineRow P.1.word) (lineExt P.1.word) β := by
    rw [letterVal, hr.1, hr.2, ← val_eq hrad, val_radV P.1.word hf.var hne, vU, pow_zero, one_mul,
      pow_one, mul_div_cancel_right₀ _ hU']
  have hmass : rad (lineRow P.1.word) (lineExt P.1.word) β =
      massRate W.2.word W.2.photon W.2.line := by rw [hf.word]; rfl
  refine ⟨?_, vr.trans hmass⟩
  let c' : Fin 9 → Fin 9 → ℝ := fun i j => val (letterVal C x) (P.1.covAt i j) / 2
  let μ' : Fin 9 → ℝ := fun i => val (letterVal C x) (P.1.meanAt i)
  have one : val x [(1, [])] = 1 := by simp [val_cons]
  have hμ (i : Fin 9) (hi : (i : ℕ) < P.1.lines.length) :
      mean (lineRow P.1.word) (lineExt P.1.word) β i = μ' i := by
    have h1 := ((hlines i (List.mem_finRange i)).resolve_left (not_not.mpr hi)).1
    have h2 := val_isClear hD' hU' h1
    rw [val_meanV P.1.word hf.var hne, vU, one, pow_zero, one_mul, pow_one, mul_one] at h2
    exact (mul_right_cancel₀ hU' h2).symm
  have hc (i j : Fin 9) (hi : (i : ℕ) < P.1.lines.length) (hj : (j : ℕ) < P.1.lines.length) :
      cov (lineRow P.1.word) β i j = c' i j := by
    have h1 := (((hlines i (List.mem_finRange i)).resolve_left (not_not.mpr hi)).2 j
      (List.mem_finRange j)).resolve_left (not_not.mpr hj)
    have h2 := val_isClear hD' hU' h1
    rw [val_covV P.1.word hf.var hne, vU, one, pow_zero, one_mul, pow_one, mul_one] at h2
    have h3 := mul_right_cancel₀ hU' h2
    simp only [c']
    rw [h3]
    ring
  have hweight : val x C.inn ^ (-d / 2) * val (letterVal C x) P.1.weight = 4 * W.1 := by
    have h2 := val_isClear hD' hU' hw
    rw [one, pow_zero, mul_one, mul_one] at h2
    refine mul_right_cancel₀ (pow_ne_zero P.1.deg hD') ?_
    rw [hf.weight, ← h2]
    ring
  have hco : pairsCoeff d W.2.word W.2.table W.2.photon W.2.line = fun k =>
      val x C.out ^ (-d / 2) * (P.2.map fun r => polyAt r.1 d * pairCoeff d c' μ' r.2 k).sum := by
    funext k
    have e : pairsCoeff d W.2.word W.2.table W.2.photon W.2.line k =
        gU (lineRow P.1.word) β ^ (-d / 2) * (P.2.map fun r => polyAt r.1 d *
          pairCoeff d (cov (lineRow P.1.word) β)
            (mean (lineRow P.1.word) (lineExt P.1.word) β) r.2 k).sum := by
      rw [hf.word, hf.table]; rfl
    rw [e, vU]
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun r hr => ?_))
    rw [pairCoeff_below d hc hμ (ht r hr).1 (ht r hr).2]
  rw [hco, second_list, val_total, ← hmass, ← vr, Real.mul_rpow hD.le hU.le, ← mul_assoc 4 W.1,
    ← hweight]
  have e : (P.2.map fun r => val (letterVal C x) (loopRow (P.1, r))).sum =
      8 * val (letterVal C x) P.1.weight * (P.2.map fun r => polyAt r.1 d *
        Electron.second (letterVal C x 0) (pairCoeff d c' μ' r.2) (y ^ 2)).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    have h3 := val_coeff (letterVal C x) (C := P.1.covAt) (M := P.1.meanAt) (c := c') (m := μ')
      (fun i j => by simp only [c']; ring) (fun i => rfl) r.2
    rw [h2] at h3
    rw [loopRow, val_mul, val_mul, val_polyS, val_secondAt _ _ _ _ _ h3, hz, h2]
    ring
  rw [e]
  ring

/-- The rows of all loops are the loops. -/
theorem val_rows (x : ℕ → ℝ) (L : List (LoopData × Pairs)) :
    val x (Sparse.total (L.flatMap fun P => P.2.map fun r => (P.1, r)) loopRow) =
      (L.map fun P => val x (Sparse.total P.2 fun r => loopRow (P.1, r))).sum := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    rw [List.map_cons, List.sum_cons, ← ih, val_total, val_total, val_total, List.flatMap_cons,
      List.map_append, List.sum_append, List.map_map]
    rfl

/-- The numerator of the table in the letters. -/
theorem val_num (hD : val x C.inn ≠ 0) (hU : val x C.out ≠ 0) (hx : x = pointD p y d)
    (hpos : ∀ i, 0 < x i) (hs : shapeOK S C = true) (hy : atomVal S (nine p y) C.y = y)
    (hz : letterVal C x 1 = y ^ 2) (hd : letterVal C x 2 = d) (h : C.atomsOK S k = true) :
    val (letterVal C x) (Sparse.total (S.tm k).num fun m => scale 4 [] (numMono C m)) =
      4 * ((S.tm k).num.map fun m => polyAt m.1 d * ((m.2.flatMap fun p =>
        List.replicate p.2 p.1).map (atomVal S (nine p y))).prod).sum := by
  simp only [TermData.atomsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  have hP (i : ℕ) : val x (ofPoly (S.p i)) = val (point (nine p y)) (ofPoly (S.p i)) := by
    rw [hx]
    refine val_point fun m hm => ?_
    rw [Data.p, List.getD_eq_getElem?_getD] at hm
    cases hi : S.P[i]? with
    | none => rw [hi] at hm; simp at hm
    | some q => rw [hi] at hm; exact hs.1.1 q (List.mem_of_getElem? hi) m hm
  have hA (i : ℕ) : val x (ofPoly (S.at i).1) = val (point (nine p y)) (ofPoly (S.at i).1) := by
    rw [hx]
    refine val_point fun m hm => ?_
    rw [Data.at, List.getD_eq_getElem?_getD] at hm
    cases hi : S.atoms[i]? with
    | none => rw [hi] at hm; simp at hm
    | some q => rw [hi] at hm; exact hs.1.2 q (List.mem_of_getElem? hi) m hm
  rw [val_total, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  rw [val_scale, numMono, val_mul, val_prodS, val_polyS, hd, List.map_nil, List.prod_nil, mul_one]
  push_cast
  refine congrArg _ (congrArg _ ?_)
  have key : ∀ q ∈ m.2, val (letterVal C x) (C.atomPow q) = atomVal S (nine p y) q.1 ^ q.2 := by
    intro q hq
    unfold TermData.atomPow
    split
    · next h3 =>
      rw [h3.1, hy, val_cons, val_nil, List.map_replicate, List.prod_replicate, hz, ← pow_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3.2)]
      simp
    · next h3 =>
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ((h2 m hm q hq).resolve_left h3)
      have hl : q.1 < C.atoms.length := by
        by_contra hl
        simp [List.getD, List.getElem?_eq_none (not_lt.mp hl)] at hg
      have h4 := h1 q.1 hl
      rw [hg] at h4
      simp only [TermData.atomOK, Bool.and_eq_true, Bool.or_eq_true] at h4
      have hP' := (val_pos hpos h4.1).ne'
      rw [val_powS, hg, Option.getD_some, atomVal, ← hA, ← hP]
      refine congrArg (· ^ q.2) ((div_eq_iff hP').mpr ?_).symm
      rcases h4.2 with h5 | h5
      · have h5 := val_isClear hD hU h5
        rw [val_mul, val_mul, pow_one, pow_one] at h5
        refine mul_right_cancel₀ (mul_ne_zero hD hU) ?_
        linear_combination -h5
      · have h5 := val_isClear hD hU h5
        rw [val_mul, val_mul, val_powS, pow_one] at h5
        refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hD) hU) ?_
        linear_combination -h5
  clear hm
  revert key
  generalize m.2 = R
  intro key
  induction R with
  | nil => rfl
  | cons q L ih =>
    rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append,
      ih fun r hr => key r (List.mem_cons_of_mem _ hr), key q List.mem_cons_self,
      List.map_replicate, List.prod_replicate]

/-- **A subtraction term is the sum of weights times loops in the dimension `d`, if the checks
succeed** and if the data describe the loops. -/
theorem termForm_of_check {T : Term} (hd : 0 < d) (hs : shapeOK S C = true)
    (h0 : C.frameOK S k = true) (h1 : C.atomsOK S k = true) (h2 : C.loopsOK = true)
    (h2' : (C.loops.zip Q).all tabOK = true) (h3 : numOK S k C Q = true)
    (hf : ∀ p ∈ allParams 6, ∀ y : ℝ, 0 < y →
      val (pointD p y d) C.energy = T.inside p.1.1 p.1.2 ∧
      List.Forall₂ (Fits d C (pointD p y d)) (C.loops.zip Q) (T.loops p.1.1 p.1.2 p.2)) :
    TermForm d S k T := by
  intro p hp y hy
  obtain ⟨hen, hfit⟩ := hf p hp y hy
  have hpos := pointD_pos (d := d) hp hy hd
  set x := pointD p y d with hx
  have x8 : x 8 = y := by simp [hx, pointD, point, nine]
  have hs' := hs
  simp only [shapeOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs'
  have hP (i : ℕ) : val (point (nine p y)) (ofPoly (S.p i)) = val x (ofPoly (S.p i)) := by
    rw [hx]
    refine (val_point fun m hm => ?_).symm
    rw [Data.p, List.getD_eq_getElem?_getD] at hm
    cases hi : S.P[i]? with
    | none => rw [hi] at hm; simp at hm
    | some q => rw [hi] at hm; exact hs'.1.1 q (List.mem_of_getElem? hi) m hm
  simp only [TermData.frameOK, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnu, hD⟩, hU⟩, hu⟩, hlet⟩, hz⟩, hy1⟩, hy2⟩, hex⟩ := h0
  have hD := val_pos hpos hD
  have hU := val_pos hpos hU
  have vz : letterVal C x 1 = y ^ 2 := by
    rw [letterVal, hlet.2.2.1, hlet.2.2.2, val_eq hz]
    simp [val_cons, x8, sq]
  have vd : letterVal C x 2 = d := by
    rw [letterVal, hs'.2.1, hs'.2.2.1, hs'.2.2.2]
    simp [val_cons, hx, pointD]
  have vy : atomVal S (nine p y) C.y = y := by
    rw [atomVal, val_eq hy1, val_eq hy2]
    simp [val_cons, point, nine]
  set R := letterVal C x 0 with hR
  have hloop : ∀ P ∈ C.loops, C.loopOK P = true := by
    simpa only [TermData.loopsOK, List.all_eq_true] using h2
  have hzip : ∀ P ∈ C.loops.zip Q, C.loopOK P.1 = true ∧ tabOK P = true := fun P hP =>
    ⟨hloop _ (List.of_mem_zip hP).1, List.all_eq_true.mp h2' P hP⟩
  set A := ((S.tm k).num.map fun m => polyAt m.1 d * ((m.2.flatMap fun p =>
    List.replicate p.2 p.1).map (atomVal S (nine p y))).prod).sum with hA
  -- the numerator
  have hnum : (val x C.inn * val x C.out) ^ (-d / 2) * A =
      ((T.loops p.1.1 p.1.2 p.2).map fun W => W.1 *
        (8 * Electron.second (massRate W.2.word W.2.photon W.2.line)
          (pairsCoeff d W.2.word W.2.table W.2.photon W.2.line) (y ^ 2))).sum := by
    refine mul_left_cancel₀ (four_ne_zero (α := ℝ)) ?_
    rw [mul_left_comm, hA, ← val_num hD.ne' hU.ne' hx hpos hs vy vz vd h1, long_eq h3, val_rows]
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    clear hex h3 h2'
    generalize C.loops.zip Q = L at hfit hzip
    generalize T.loops p.1.1 p.1.2 p.2 = Q at hfit
    induction hfit with
    | nil => rfl
    | cons h _ ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ih fun P hP => hzip P (List.mem_cons_of_mem _ hP),
        (val_loopSum hD hU ⟨hlet.1, hlet.2.1⟩ vz vd h (hzip _ List.mem_cons_self).1
          (hzip _ List.mem_cons_self).2).1]
  -- the determinant and the exponent
  have hpow : ev (S.p (S.tm k).u) (ThmR.ext (nine p y)) ^ (-(d : ℂ) / 2) =
      (((val x C.inn * val x C.out) ^ (-d / 2) : ℝ) : ℂ) := by
    rw [ev_ofPoly, hP, val_eq hu, val_mul, Complex.ofReal_cpow (mul_pos hD hU).le]
    push_cast
    rfl
  obtain ⟨X, hexp, hX⟩ : ∃ X : ℝ, ((S.tm k).ex.map fun e =>
      ev (S.p e.1) (ThmR.ext (nine p y)) / ev (S.p e.2) (ThmR.ext (nine p y))).sum = (X : ℂ) ∧
      ∀ P ∈ C.loops, X = T.inside p.1.1 p.1.2 +
        val x (Sparse.total (List.range P.lines.length) P.lineSum) + y ^ 2 * R := by
    split at hex
    · next a b c e hT =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hex
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex
      have h5 := val_eq h3 x
      have hd := (val_pos hpos h4).ne'
      have e8 : ((([8, 8] : List ℕ).map x).prod) = y ^ 2 := by simp [x8, sq]
      have e0 : val x [(1, [])] = 1 := by simp [val_cons]
      rw [val_mul, val_mul, val_scale, e8] at h5
      refine ⟨val x (ofPoly (S.p a)) + y ^ 2 * R, ?_, fun P hP => ?_⟩
      · rw [hT]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev_ofPoly, hP]
        rw [val_eq h2, e0, ← Complex.ofReal_div, ← Complex.ofReal_div, add_zero,
          ← Complex.ofReal_add, div_one]
        refine congrArg _ (congrArg _ ((div_eq_iff hd).mpr ?_))
        rw [hR, letterVal, hlet.1, hlet.2.1]
        have := hU.ne'
        field_simp
        rw [h5]
        push_cast
        ring
      · rw [val_eq (h1 P hP), val_append, hen]
    · exact absurd hex (by simp)
  have hdens : (only S k).dens d (nine p y) =
      (((val x C.inn * val x C.out) ^ (-d / 2) * A * Real.exp (-X) : ℝ) : ℂ) := by
    have e : (only S k).dens d (nine p y) =
        (∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1)) *
          ([S.tm k].map fun T => S.tval T d (ThmR.ext (nine p y))).sum := rfl
    have e1 : ∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1) = 1 := by
      rw [hnu]
      refine Finset.prod_eq_one fun i _ => ?_
      fin_cases i <;> simp
    rw [e, e1, one_mul, List.map_singleton, List.sum_singleton, Data.tval, num_atoms, hpow, hexp,
      ← hA]
    push_cast
    ring
  have hall : ∀ W ∈ T.loops p.1.1 p.1.2 p.2, X = T.inside p.1.1 p.1.2 + ∑ i, W.2.line i +
      y ^ 2 * massRate W.2.word W.2.photon W.2.line := by
    clear hex h3 hnum h2'
    have hX' : ∀ P ∈ C.loops.zip Q, X = T.inside p.1.1 p.1.2 +
        val x (Sparse.total (List.range P.1.lines.length) P.1.lineSum) + y ^ 2 * R := fun P hP =>
      hX _ (List.of_mem_zip hP).1
    generalize C.loops.zip Q = L at hfit hzip hX'
    generalize T.loops p.1.1 p.1.2 p.2 = Q at hfit
    induction hfit with
    | nil => simp
    | cons h _ ih =>
      intro W hW
      rcases List.mem_cons.mp hW with rfl | hW
      · rw [hX' _ List.mem_cons_self, h.line, hR,
          (val_loopSum hD hU ⟨hlet.1, hlet.2.1⟩ vz vd h (hzip _ List.mem_cons_self).1
            (hzip _ List.mem_cons_self).2).2]
      · exact ih (fun P hP => hzip P (List.mem_cons_of_mem _ hP))
          (fun P hP => hX' P (List.mem_cons_of_mem _ hP)) W hW
  rw [hdens, Complex.ofReal_re, hnum, Term.sum]
  have e3 : ((T.loops p.1.1 p.1.2 p.2).map fun W => W.1 * W.2.second d (y ^ 2)).sum =
      Real.exp (T.inside p.1.1 p.1.2 - X) * ((T.loops p.1.1 p.1.2 p.2).map fun W => W.1 *
        (8 * Electron.second (massRate W.2.word W.2.photon W.2.line)
          (pairsCoeff d W.2.word W.2.table W.2.photon W.2.line) (y ^ 2))).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun W hW => ?_)
    rw [Loop.second, expCurve_second, hall W hW, show T.inside p.1.1 p.1.2 -
      (T.inside p.1.1 p.1.2 + ∑ i, W.2.line i + y ^ 2 * massRate W.2.word W.2.photon W.2.line) =
        -∑ i, W.2.line i + -(y ^ 2 * massRate W.2.word W.2.photon W.2.line) by ring, Real.exp_add]
    ring
  rw [e3, sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]
  ring

end Sound

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
