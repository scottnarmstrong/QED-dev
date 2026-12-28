/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceInner
public import QED.FourLoop.LoopC.LoopWords
public import QED.FourLoop.LoopC.TableBare

/-!
# Group IV(c): the eight traces as sums over the words of the closed loop

`IsPlace k d L` says that the products of the trace `k` are the list `L` of labels. By `sum_numer`
these products are a sum over the 150 words of the closed loop: a coefficient times one trace of the
open line. The trace is cyclic, so the line can begin at any place.

* `placeCut`, `placeWord`: the open line with its end, in the order of the computation;
* `loopCoef`: the coefficient of a word, times the powers of the lines that are missing;
* `lineTrace`: the trace of the open line with the letters of a word;
* `isPlace_iff`: **`IsPlace` is an equality for the sum over the words.**
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace
open QED.FourLoop.LoopB QED.FourLoop.LoopB.Table
open MvPolynomial (C X)

namespace QED.FourLoop.LoopC

/-- The place in the word of the trace `k` where the computation begins. -/
def placeCut : Fin 8 → ℕ := ![0, 0, 2, 8, 2, 6, 7, 7]

/-- The open line of the trace `k` with its end, in the order of the computation. With inner photon
it is `γ c γ a` with the index `5` of the photon, where the computation begins with `a`. This is the
part inside the inner photon for the trace `3`, and the part outside for the other traces. -/
def placeWord (k : Fin 8) : List (Factor Mom) :=
  ((placeTerm k).word ++ lineEnd).drop (placeCut k) ++
    ((placeTerm k).word ++ lineEnd).take (placeCut k)

/-- The scalar products as polynomials in the variables of the family. -/
noncomputable def placeDot (k : Fin 8) : Mom → Mom → MvPolynomial (Fin 14) ℝ :=
  dotOf (gramF (placeFam k) 1 X)

/-- The powers of the lines for the product number `q` of the loop. -/
def loopPowers (k : Fin 8) (q : ℕ) (h : Fin 14) : ℕ :=
  (([0, 1, 2] ++ loopDen q ++ (placeTerm k).den).map fun a =>
    (renumber (placeFam k)).getD a 14).count h.val

/-- **The coefficient of a word** of the closed loop in the trace `k`, times the powers of the lines
that are missing. -/
noncomputable def loopCoef (k : Fin 8) (s : List (ℕ × ℤ × ℕ × List (ℕ × ℕ))) :
    MvPolynomial (Fin 14) ℝ :=
  (s.map fun t => missing (placeTop k) (loopPowers k t.1) *
    (t.2.1 * dotsVal (placeDot k) (loopVec lF) t.2.2.2)).sum

/-- **The trace of the open line** with the letters of the word `w` in the places of the indices. -/
noncomputable def lineTrace (k : Fin 8) (d : ℝ) (w : List ℕ) : MvPolynomial (Fin 14) ℝ :=
  wordTrace (C d) (placeDot k) 1 ((placeWord k).map (Factor.sub (siteLetter (loopVec lF) w)))

theorem gramF_comm {R : Type*} [CommRing R] [Algebra ℝ R] (F : Fin 3) (M : ℝ) (Y : Fin 14 → R)
    (a b : Fin 5) : gramF F M Y a b = gramF F M Y b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem placeDot_comm (k : Fin 8) (v w : Mom) : placeDot k v w = placeDot k w v :=
  dotOf_comm (gramF_comm _ _ _) v w

/-- The name of the index in a factor of a line with the letters of a word, if it is an index. -/
def nameOf (w : List ℕ) : Factor Mom → Option ℕ
  | .site (.idx q) => match w[q]? with
    | some c => if c < 8 then none else some c
    | none => some q
  | _ => none

/-- The names of the indices in a line with the letters of a word. -/
def namesOf (w : List ℕ) (s : List (Factor Mom)) : List ℕ := s.filterMap (nameOf w)

theorem countF_sub (q : ℕ) (w : List ℕ) (v : ℕ → Mom) (s : List (Factor Mom)) :
    countF q (s.map (Factor.sub (siteLetter v w))) = (namesOf w s).count q := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.map_cons, countF, List.countP_cons, ← countF, ih, namesOf, namesOf,
      List.filterMap_cons]
    rcases x with (u | r) | u
    · simp [nameOf, Factor.sub, Letter.sub]
    · cases h : w[r]? with
      | none => simp [nameOf, Factor.sub, Letter.sub, siteLetter, h, List.count_cons]
      | some c => by_cases hc : c < 8 <;>
          simp [nameOf, Factor.sub, Letter.sub, siteLetter, h, hc, List.count_cons]
    · simp [nameOf, Factor.sub]

/-- Each index occurs twice. -/
theorem names_twice : ∀ k : Fin 8, ∀ w ∈ loopWords, ∀ q ∈ namesOf w.1 (placeWord k),
    (namesOf w.1 (placeWord k)).count q = 2 := by decide +kernel

/-- The trace of the open line does not depend on the place where the line begins. -/
theorem lineTrace_eq (k : Fin 8) (d : ℝ) {w : List ℕ × List (ℕ × ℤ × ℕ × List (ℕ × ℕ))}
    (hw : w ∈ loopWords) : lineTrace k d w.1 =
      wordTrace (C d) (placeDot k) 1 (((placeTerm k).word ++ lineEnd).map
        (Factor.sub (siteLetter (loopVec lF) w.1))) := by
  have h : PairedF ((placeWord k).map (Factor.sub (siteLetter (loopVec lF) w.1))) := fun q => by
    rw [countF_sub]
    by_cases hq : q ∈ namesOf w.1 (placeWord k)
    · exact .inr (names_twice k w hw q hq)
    · exact .inl (List.count_eq_zero.2 hq)
  rw [placeWord, List.map_append] at h
  rw [lineTrace, placeWord, List.map_append, wordTrace_append_comm (placeDot_comm k) h,
    ← List.map_append, List.take_append_drop]

theorem count_word : ∀ k : Fin 8, ∀ q ∈ [3, 4, 8, 9], countF q (placeTerm k).word = 0 := by
  decide +kernel

theorem coef_term : ∀ k : Fin 8, (placeTerm k).coef = 1 := by decide

/-- **The products of the trace `k` are a sum over the words of the closed loop.** -/
theorem sum_words (k : Fin 8) (d : ℝ) :
    ((full lF [placeTerm k]).map fun τ => missing (placeTop k) (powersF (placeFam k) τ) *
      numer (C d) (C 1) (gramF (placeFam k) 1 X) τ).sum =
    (loopWords.map fun w => loopCoef k w.2 * lineTrace k d w.1).sum := by
  have h := sum_numer lF (placeTerm k) (count_word k) (C d : MvPolynomial (Fin 14) ℝ) (C 1)
    (G := gramF (placeFam k) 1 X) (gramF_comm _ _ _) fun s => missing (placeTop k) fun h =>
      (s.map fun a => (renumber (placeFam k)).getD a 14).count h.val
  refine h.trans ?_
  rw [coef_term, Int.cast_one, one_mul]
  refine congrArg _ (List.map_congr_left fun w hw => ?_)
  rw [lineTrace_eq k d hw, loopCoef, placeDot]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  rw [map_one, one_pow, one_mul]
  rfl

/-- **The hypothesis for one trace, in the form of the computation.** -/
theorem isPlace_iff {k : Fin 8} {d : ℝ} {L : ℕ →₀ Polynomial ℤ} : IsPlace k d L ↔
    (loopWords.map fun w => loopCoef k w.2 * lineTrace k d w.1).sum =
      listPoly d (placeTop k) L := by
  rw [IsPlace, sum_words]

end QED.FourLoop.LoopC

end
