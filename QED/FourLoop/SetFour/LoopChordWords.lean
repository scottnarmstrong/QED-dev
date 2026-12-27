/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopMassWords

/-!
# The graphs with an inner photon as loops with five sites

An inner photon attached to a loop with five sites has fifteen places. In twelve of them the lines
inside the photon carry its momentum `l`: `stayFive`. In the other three the photon encloses the
external photon at the site `0`. The lines between its ends which do not contain the site `0` are
then the lines with `l`, and the loop is the one with the loop momentum `L + l` and the photon
momentum `-l`: `turnFive`.

* `chordRing_eq`: the 60 graphs are the sum of these terms over the orders of the photons and the
  places of the derivative.
-/

@[expose] public section

open MeasureTheory Matrix
open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB

open QED.FourLoop.Ring

/-- The places of the inner photon which do not enclose the site `0`. -/
noncomputable def stayFive (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) : ℂ :=
  ∑ j, selfFive N P l j +
    (vertFive N P l 1 + vertFive N P l 2 + vertFive N P l 3 + vertFive N P l 4) +
      (pairFive N P l 1 + pairFive N P l 2 + pairFive N P l 3)

/-- The places of the inner photon which enclose the site `0`. -/
noncomputable def turnFive (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) : ℂ :=
  vertFive N P l 0 + pairFive N P l 0 + pairFive N P l 4

theorem chordFive_eq (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) :
    chordFive N P l = stayFive N P l + turnFive N P l := by
  simp only [chordFive, stayFive, turnFive, Fin.sum_univ_five]
  ring

/-- The word with the ends of the inner photon on the lines `x.1` and `x.2`. -/
def chordAt (w : List Letter) (x : ℕ × ℕ) : List Letter := (w.insertIdx x.2 4).insertIdx x.1 3

/-- The fifteen places. -/
def places : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (0, 1), (1, 2), (2, 3), (3, 4), (0, 2), (1, 3), (2, 4),
    (0, 4), (1, 4), (0, 3)]

private theorem perm_chord (i : Fin 6) :
    ((List.finRange 10).flatMap fun c => softWords (wordC i c)).Perm
      (((List.finRange 4).filter fun t => ∃ r, source i r = 2 ∧ t.val ≤ r.val).flatMap fun t =>
        places.map fun x => chordAt (baseWord i t) x) := by
  revert i
  decide +kernel

/-- The trace of a loop which starts inside the site `0`. -/
private theorem five_rot (N S : Fin 5 → Mat) (M X : Mat) (h : N 0 = M * X) : five N S =
    (X * (S 0 * (N 1 * (S 1 * (N 2 * (S 2 * (N 3 * (S 3 * (N 4 * (S 4 * M)))))))))).trace := by
  rw [five_eq, h, Matrix.mul_assoc M, Matrix.mul_assoc M, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-! ### The sum over the index of the inner photon -/

private theorem five_site_sum (N S : Fin 5 → Mat) (j : Fin 5) (X : Fin 4 → Mat) :
    five (Function.update N j (∑ ν, X ν)) S = ∑ ν, five (Function.update N j (X ν)) S := by
  obtain ⟨A, B, h⟩ : ∃ A B : Mat, ∀ Y, five (Function.update N j Y) S = (A * Y * B).trace := by
    simp only [five_eq]
    fin_cases j
    · exact ⟨1, S 0 * (N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4)))), fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
    · exact ⟨N 0 * S 0, S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4))), fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
    · exact ⟨N 0 * S 0 * N 1 * S 1, S 2 * (N 3 * S 3 * (N 4 * S 4)), fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
    · exact ⟨N 0 * S 0 * N 1 * S 1 * N 2 * S 2, S 3 * (N 4 * S 4), fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
    · exact ⟨N 0 * S 0 * N 1 * S 1 * N 2 * S 2 * N 3 * S 3, S 4, fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
  simp only [h, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]

private theorem five_line_sum (N S : Fin 5 → Mat) (j : Fin 5) (X : Fin 4 → Mat) :
    five N (Function.update S j (∑ ν, X ν)) = ∑ ν, five N (Function.update S j (X ν)) := by
  obtain ⟨A, B, h⟩ : ∃ A B : Mat, ∀ Y, five N (Function.update S j Y) = (A * Y * B).trace := by
    simp only [five_eq]
    fin_cases j
    · exact ⟨N 0, N 1 * S 1 * (N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4))), fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
    · exact ⟨N 0 * S 0 * N 1, N 2 * S 2 * (N 3 * S 3 * (N 4 * S 4)), fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
    · exact ⟨N 0 * S 0 * N 1 * S 1 * N 2, N 3 * S 3 * (N 4 * S 4), fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
    · exact ⟨N 0 * S 0 * N 1 * S 1 * N 2 * S 2 * N 3, N 4 * S 4, fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
    · exact ⟨N 0 * S 0 * N 1 * S 1 * N 2 * S 2 * N 3 * S 3 * N 4, 1, fun Y => by
        simp [Function.update, Matrix.mul_assoc]⟩
  simp only [h, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]

/-- One index of the inner photon with the matrix `g`: the self-energy on the line `j`. -/
private noncomputable def selfAt (g : Mat) (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4)
    (j : Fin 5) : ℂ := five N (Function.update (props P) j
      (propE (P j) * (g * propE (P j + l) * g) * propE (P j)))

private noncomputable def vertAt (g : Mat) (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4)
    (j : Fin 5) : ℂ := five (Function.update N j
      (g * propE (P (j - 1) + l) * N j * propE (P j + l) * g)) (props P)

private noncomputable def pairAt (g : Mat) (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4)
    (j : Fin 5) : ℂ := five
    (Function.update (Function.update N j (g * propE (P (j - 1) + l) * N j)) (j + 1)
      (N (j + 1) * propE (P (j + 1) + l) * g)) (Function.update (props P) j (propE (P j + l)))

private theorem selfFive_eq (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    selfFive N P l j = ∑ ν, selfAt (gammaE ν) N P l j := by
  rw [selfFive, selfE, Finset.mul_sum, Finset.sum_mul, five_line_sum]
  rfl

private theorem vertFive_eq (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    vertFive N P l j = ∑ ν, vertAt (gammaE ν) N P l j := by
  rw [vertFive, vertE, five_site_sum]
  rfl

private theorem pairFive_eq (N : Fin 5 → Mat) (P : Fin 5 → E4) (l : E4) (j : Fin 5) :
    pairFive N P l j = ∑ ν, pairAt (gammaE ν) N P l j := rfl

section Words

variable (U : Mat) (V : Letter → Mat) (k₁ k₃ L l : E4) (a b c d : Letter) (g : Mat)

/-- The line momenta of a word of four letters. -/
private noncomputable def lines (L : E4) : Fin 5 → E4 := fun j =>
  L + total (([a, b, c, d].drop j).map (site V k₁ k₃ 0))

variable (h3 : V 3 = g) (h4 : V 4 = g) (hf : ∀ s ∈ [a, b, c, d], flow k₁ k₃ l s = flow k₁ k₃ 0 s)

include h3 h4 hf

private theorem self_word (j : Fin 5) : val U V k₁ k₃ (chordAt [a, b, c, d] (j, j)) (L, l) =
    five ![U, V a, V b, V c, V d] (Function.update (props (lines V k₁ k₃ a b c d L)) j
      (propE (lines V k₁ k₃ a b c d L j) * (g * propE (lines V k₁ k₃ a b c d L j + l) * g) *
        propE (lines V k₁ k₃ a b c d L j))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨ha, hb, hc, hd⟩ := hf
  have f3 : flow k₁ k₃ l 3 = -l := by simp [flow]
  have f4 : flow k₁ k₃ l 4 = l := by simp [flow]
  rw [five_eq]
  fin_cases j <;>
    simp [chordAt, val, run, total, site, lines, h3, h4, ha, hb, hc, hd, f3, f4, props,
      Function.update, Matrix.mul_assoc] <;> abel_nf

private theorem vert_word (j : Fin 4) :
    val U V k₁ k₃ (chordAt [a, b, c, d] (j, j + 1)) (L, l) =
      five (Function.update ![U, V a, V b, V c, V d] j.succ
        (g * propE (lines V k₁ k₃ a b c d L (j.succ - 1) + l) * ![U, V a, V b, V c, V d] j.succ *
          propE (lines V k₁ k₃ a b c d L j.succ + l) * g)) (props (lines V k₁ k₃ a b c d L)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨ha, hb, hc, hd⟩ := hf
  have f3 : flow k₁ k₃ l 3 = -l := by simp [flow]
  have f4 : flow k₁ k₃ l 4 = l := by simp [flow]
  rw [five_eq]
  fin_cases j <;>
    simp [chordAt, val, run, total, site, lines, h3, h4, ha, hb, hc, hd, f3, f4, props,
      Function.update, Matrix.mul_assoc] <;> abel_nf

private theorem pair_word (j : Fin 3) :
    val U V k₁ k₃ (chordAt [a, b, c, d] (j, j + 2)) (L, l) =
      five (Function.update (Function.update ![U, V a, V b, V c, V d] j.succ.castSucc
        (g * propE (lines V k₁ k₃ a b c d L (j.succ.castSucc - 1) + l) *
          ![U, V a, V b, V c, V d] j.succ.castSucc)) (j.succ.castSucc + 1)
          (![U, V a, V b, V c, V d] (j.succ.castSucc + 1) *
            propE (lines V k₁ k₃ a b c d L (j.succ.castSucc + 1) + l) * g))
        (Function.update (props (lines V k₁ k₃ a b c d L)) j.succ.castSucc
          (propE (lines V k₁ k₃ a b c d L j.succ.castSucc + l))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨ha, hb, hc, hd⟩ := hf
  have f3 : flow k₁ k₃ l 3 = -l := by simp [flow]
  have f4 : flow k₁ k₃ l 4 = l := by simp [flow]
  rw [five_eq]
  fin_cases j <;>
    simp [chordAt, val, run, total, site, lines, h3, h4, ha, hb, hc, hd, f3, f4, props,
      Function.update, Matrix.mul_assoc] <;> abel_nf

private theorem turn_vert : val U V k₁ k₃ (chordAt [a, b, c, d] (0, 4)) (L, l) =
    five (Function.update ![U, V a, V b, V c, V d] 0
      (g * propE (lines V k₁ k₃ a b c d (L + l) (0 - 1) + -l) * ![U, V a, V b, V c, V d] 0 *
        propE (lines V k₁ k₃ a b c d (L + l) 0 + -l) * g))
          (props (lines V k₁ k₃ a b c d (L + l))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨ha, hb, hc, hd⟩ := hf
  have f3 : flow k₁ k₃ l 3 = -l := by simp [flow]
  have f4 : flow k₁ k₃ l 4 = l := by simp [flow]
  rw [five_rot _ _ (g * propE (lines V k₁ k₃ a b c d (L + l) (0 - 1) + -l))
    (U * propE (lines V k₁ k₃ a b c d (L + l) 0 + -l) * g) (by simp [Matrix.mul_assoc])]
  simp [chordAt, val, run, total, site, lines, h3, h4, ha, hb, hc, hd, f3, f4, props,
    Function.update, Matrix.mul_assoc]
  abel_nf

private theorem turn_first : val U V k₁ k₃ (chordAt [a, b, c, d] (1, 4)) (L, l) =
    five (Function.update (Function.update ![U, V a, V b, V c, V d] 0
      (g * propE (lines V k₁ k₃ a b c d (L + l) (0 - 1) + -l) * ![U, V a, V b, V c, V d] 0)) (0 + 1)
        (![U, V a, V b, V c, V d] (0 + 1) *
          propE (lines V k₁ k₃ a b c d (L + l) (0 + 1) + -l) * g))
      (Function.update (props (lines V k₁ k₃ a b c d (L + l))) 0
        (propE (lines V k₁ k₃ a b c d (L + l) 0 + -l))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨ha, hb, hc, hd⟩ := hf
  have f3 : flow k₁ k₃ l 3 = -l := by simp [flow]
  have f4 : flow k₁ k₃ l 4 = l := by simp [flow]
  rw [five_rot _ _ (g * propE (lines V k₁ k₃ a b c d (L + l) (0 - 1) + -l)) U
    (by simp [Matrix.mul_assoc])]
  simp [chordAt, val, run, total, site, lines, h3, h4, ha, hb, hc, hd, f3, f4, props,
    Function.update, Matrix.mul_assoc]
  abel_nf

private theorem turn_last : val U V k₁ k₃ (chordAt [a, b, c, d] (0, 3)) (L, l) =
    five (Function.update (Function.update ![U, V a, V b, V c, V d] 4
      (g * propE (lines V k₁ k₃ a b c d (L + l) (4 - 1) + -l) * ![U, V a, V b, V c, V d] 4)) (4 + 1)
        (![U, V a, V b, V c, V d] (4 + 1) *
          propE (lines V k₁ k₃ a b c d (L + l) (4 + 1) + -l) * g))
      (Function.update (props (lines V k₁ k₃ a b c d (L + l))) 4
        (propE (lines V k₁ k₃ a b c d (L + l) 4 + -l))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
  obtain ⟨ha, hb, hc, hd⟩ := hf
  have f3 : flow k₁ k₃ l 3 = -l := by simp [flow]
  have f4 : flow k₁ k₃ l 4 = l := by simp [flow]
  rw [five_eq]
  simp [chordAt, val, run, total, site, lines, h3, h4, ha, hb, hc, hd, f3, f4, props,
    Function.update, Matrix.mul_assoc]
  abel_nf

/-- The fifteen words with one index of the inner photon. -/
private theorem words_sum :
    ((places.map fun x => chordAt [a, b, c, d] x).map fun w => val U V k₁ k₃ w (L, l)).sum =
      ∑ j, selfAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l j +
        ((vertAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l 1 +
          vertAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l 2 +
          vertAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l 3 +
          vertAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l 4) +
        (pairAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l 1 +
          pairAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l 2 +
          pairAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l 3) +
        (vertAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d (L + l)) (-l) 0 +
          pairAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d (L + l)) (-l) 0 +
          pairAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d (L + l)) (-l) 4)) := by
  obtain ⟨A, hA⟩ : ∃ A : Fin 5 → ℂ,
      A = selfAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 5 → ℂ,
      B = vertAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin 5 → ℂ,
      D = pairAt g ![U, V a, V b, V c, V d] (lines V k₁ k₃ a b c d L) l := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℂ,
      F = fun x => val U V k₁ k₃ (chordAt [a, b, c, d] x) (L, l) := ⟨_, rfl⟩
  have s (j : Fin 5) : F (j, j) = A j := by
    rw [hF, hA]; exact self_word U V k₁ k₃ L l a b c d g h3 h4 hf j
  have v (j : Fin 4) : F (j, j + 1) = B j.succ := by
    rw [hF, hB]; exact vert_word U V k₁ k₃ L l a b c d g h3 h4 hf j
  have p (j : Fin 3) : F (j, j + 2) = D j.succ.castSucc := by
    rw [hF, hD]; exact pair_word U V k₁ k₃ L l a b c d g h3 h4 hf j
  have t1 : F (0, 4) = vertAt g ![U, V a, V b, V c, V d]
      (lines V k₁ k₃ a b c d (L + l)) (-l) 0 := by
    rw [hF]; exact turn_vert U V k₁ k₃ L l a b c d g h3 h4 hf
  have t2 : F (1, 4) = pairAt g ![U, V a, V b, V c, V d]
      (lines V k₁ k₃ a b c d (L + l)) (-l) 0 := by
    rw [hF]; exact turn_first U V k₁ k₃ L l a b c d g h3 h4 hf
  have t3 : F (0, 3) = pairAt g ![U, V a, V b, V c, V d]
      (lines V k₁ k₃ a b c d (L + l)) (-l) 4 := by
    rw [hF]; exact turn_last U V k₁ k₃ L l a b c d g h3 h4 hf
  have s0 : F (0, 0) = A 0 := s 0
  have s1 : F (1, 1) = A 1 := s 1
  have s2 : F (2, 2) = A 2 := s 2
  have s3 : F (3, 3) = A 3 := s 3
  have s4 : F (4, 4) = A 4 := s 4
  have v0 : F (0, 1) = B 1 := v 0
  have v1 : F (1, 2) = B 2 := v 1
  have v2 : F (2, 3) = B 3 := v 2
  have v3 : F (3, 4) = B 4 := v 3
  have p0 : F (0, 2) = D 1 := p 0
  have p1 : F (1, 3) = D 2 := p 1
  have p2 : F (2, 4) = D 3 := p 2
  have e : ((places.map fun x => chordAt [a, b, c, d] x).map
      fun w => val U V k₁ k₃ w (L, l)).sum = (places.map F).sum := by
    rw [List.map_map, hF]; rfl
  rw [e, ← t1, ← t2, ← t3, ← hA, ← hB, ← hD, Fin.sum_univ_five]
  simp only [places, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s0, s1, s2, s3, s4,
    v0, v1, v2, v3, p0, p1, p2]
  ring

end Words

/-- The fifteen words of one loop with five sites. -/
private theorem places_eq (i : Fin 6) (t : Fin 4) (k₁ k₃ L l : E4) (a : Fin 3 → Fin 4)
    (u ρ : Fin 4) : ∑ ν : Fin 4, ((places.map fun x => chordAt (baseWord i t) x).map fun w =>
      val (gammaE u) (vertC (Fin.append ![a 0, a 1, a 2, ν] ![a 0, a 1, a 2, ν]) ρ)
        k₁ k₃ w (L, l)).sum =
      stayFive (fun j => gammaE (wordSite i t a u ρ j)) (fun j => L + wordMom i t k₁ k₃ j) l +
        turnFive (fun j => gammaE (wordSite i t a u ρ j))
          (fun j => L + l + wordMom i t k₁ k₃ j) (-l) := by
  simp only [stayFive, turnFive, selfFive_eq, vertFive_eq, pairFive_eq]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  set V := vertC (Fin.append ![a 0, a 1, a 2, ν] ![a 0, a 1, a 2, ν]) ρ with hV
  obtain ⟨b, c, d, e, h1, h2, h3, h4⟩ := base_letters i t a u ρ V
    (fun r => by fin_cases r <;> rfl) rfl
  have hl (L : E4) : lines V k₁ k₃ b c d e L = fun j => L + wordMom i t k₁ k₃ j := by
    funext n
    rw [lines, h3]
  rw [h1, words_sum (gammaE u) V k₁ k₃ L l b c d e (gammaE ν) rfl rfl (h4 k₁ k₃ l), h2, hl, hl]
  ring

/-- **The 60 graphs with an inner photon are loops with five sites.** -/
theorem chordRing_eq (k₁ k₃ L l : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    chordRing k₁ k₃ L l a u ρ = ∑ i : Fin 6, ∑ t : Fin 4, wordCoeff i t *
      (stayFive (fun j => gammaE (wordSite i t a u ρ j)) (fun j => L + wordMom i t k₁ k₃ j) l +
        turnFive (fun j => gammaE (wordSite i t a u ρ j))
          (fun j => L + l + wordMom i t k₁ k₃ j) (-l)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← places_eq, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))
    (t := (Finset.univ : Finset (Fin 4)))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  set g : List Letter → ℂ := fun w => val (gammaE u)
    (vertC (Fin.append ![a 0, a 1, a 2, ν] ![a 0, a 1, a 2, ν]) ρ) k₁ k₃ w (L, l) with hg
  have h0 (c : Fin 10) : softRing (chordB i c) ![k₁, k₃ - k₁, L, l]
      (Fin.append ![a 0, a 1, a 2, ν] ![a 0, a 1, a 2, ν]) u ρ =
        ((softWords (wordC i c)).map g).sum := softRing_chord i c k₁ k₃ (L, l) _ u ρ
  have h1 : ∑ c : Fin 10, ((softWords (wordC i c)).map g).sum =
      (((List.finRange 10).flatMap fun c => softWords (wordC i c)).map g).sum := by
    rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map, ← List.sum_ofFn,
      List.ofFn_eq_map]
    rfl
  have h3 (m : List (Fin 4)) : (((m.filter fun t => ∃ r, source i r = 2 ∧ t.val ≤ r.val).flatMap
      fun t => places.map fun x => chordAt (baseWord i t) x).map g).sum =
      (m.map fun t => wordCoeff i t *
        ((places.map fun x => chordAt (baseWord i t) x).map g).sum).sum := by
    induction m with
    | nil => rfl
    | cons t m ih =>
      rw [List.map_cons, List.sum_cons, ← ih, List.filter_cons]
      by_cases h : ∃ r, source i r = 2 ∧ t.val ≤ r.val
      · rw [wordCoeff, ite_eq_left h, one_mul]
        simp [h]
      · rw [wordCoeff, ite_eq_right h, zero_mul, zero_add]
        simp [h]
  simp only [h0]
  rw [h1, ((perm_chord i).map g).sum_eq, h3, ← List.sum_ofFn, List.ofFn_eq_map]

end QED.FourLoop.LoopB

end
