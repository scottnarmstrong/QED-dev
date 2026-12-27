/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkRoute
public import QED.DimReg.FormalTraceMatrix

/-!
# Group IV(b): the products of the subtracted loop as places

* `shape`: for every place, the place of the inner photon among the fifteen places of `subPlace`,
  the five sites and the lines after them; `shape_spec`: the functions of `LinkRoute` have these
  values;
* `facMat`: the matrix of a factor of a word;
* `subWords_eq`: the sum of the traces of the products `subWords` is `placeSum`, the sum of the
  traces of the subtracted loop. The propagators only have to satisfy the first step of the
  expansion in the momentum of the inner photon.
-/

@[expose] public section

open QED.DimReg QED.DimReg.FormalTrace QED.TotalProof.Lbl Matrix
open QED.FourLoop.LoopB.Labels hiding Place

namespace QED.FourLoop.LoopB.Link

open QED.FourLoop.Ring

variable {E : Fin 3} {w : Fin 27}

/-! ### The thirty shapes -/

/-- For each place: the number among the places of `subPlace`, whether three sites are inside the
inner photon, the five sites, and the lines after them. -/
def shape (vert : Bool) (fst snd : Fin 5) :
    Labels.Place × Bool × (Fin 5 → Fin 5) × (Fin 5 → Fin 5) :=
  match vert, fst, snd with
  | false, 0, 0 => ((0, 2), false, ![2, 3, 4, 0, 1], ![0, 0, 0, 3, 4])
  | false, 0, 1 => ((1, 2), false, ![2, 3, 4, 0, 1], ![0, 0, 0, 3, 4])
  | false, 0, 2 => ((0, 1), false, ![2, 3, 4, 0, 1], ![0, 0, 0, 3, 4])
  | false, 0, 3 => ((0, 1), false, ![2, 3, 0, 4, 1], ![0, 0, 3, 3, 4])
  | false, 0, 4 => ((0, 1), false, ![2, 3, 0, 1, 4], ![0, 0, 3, 4, 4])
  | false, 1, 1 => ((2, 1), false, ![2, 3, 4, 0, 1], ![0, 0, 0, 3, 4])
  | false, 1, 2 => ((1, 1), false, ![2, 3, 4, 0, 1], ![0, 0, 0, 3, 4])
  | false, 1, 3 => ((1, 1), false, ![2, 3, 0, 4, 1], ![0, 0, 3, 3, 4])
  | false, 1, 4 => ((1, 1), false, ![2, 3, 0, 1, 4], ![0, 0, 3, 4, 4])
  | false, 2, 2 => ((0, 0), false, ![2, 3, 4, 0, 1], ![0, 0, 0, 3, 4])
  | false, 2, 3 => ((0, 0), false, ![2, 3, 0, 4, 1], ![0, 0, 3, 3, 4])
  | false, 2, 4 => ((0, 0), false, ![2, 3, 0, 1, 4], ![0, 0, 3, 4, 4])
  | false, 3, 3 => ((0, 0), false, ![2, 0, 3, 4, 1], ![0, 3, 3, 3, 4])
  | false, 3, 4 => ((0, 0), false, ![2, 0, 3, 1, 4], ![0, 3, 3, 4, 4])
  | false, 4, 4 => ((0, 0), false, ![2, 0, 1, 3, 4], ![0, 3, 4, 4, 4])
  | true, 0, 0 => ((1, 3), false, ![2, 3, 4, 0, 1], ![0, 0, 0, 3, 4])
  | true, 0, 1 => ((2, 2), false, ![2, 3, 4, 0, 1], ![0, 0, 0, 3, 4])
  | true, 0, 2 => ((2, 2), false, ![2, 3, 0, 4, 1], ![0, 0, 3, 3, 4])
  | true, 0, 3 => ((1, 2), false, ![2, 3, 0, 4, 1], ![0, 0, 3, 3, 4])
  | true, 0, 4 => ((1, 2), false, ![2, 3, 0, 1, 4], ![0, 0, 3, 4, 4])
  | true, 1, 1 => ((2, 4), true, ![2, 3, 4, 0, 1], ![0, 0, 0, 3, 4])
  | true, 1, 2 => ((2, 4), true, ![2, 3, 0, 4, 1], ![0, 0, 3, 3, 4])
  | true, 1, 3 => ((2, 1), false, ![2, 3, 0, 4, 1], ![0, 0, 3, 3, 4])
  | true, 1, 4 => ((2, 1), false, ![2, 3, 0, 1, 4], ![0, 0, 3, 4, 4])
  | true, 2, 2 => ((2, 4), true, ![2, 0, 3, 4, 1], ![0, 3, 3, 3, 4])
  | true, 2, 3 => ((2, 1), false, ![2, 0, 3, 4, 1], ![0, 3, 3, 3, 4])
  | true, 2, 4 => ((2, 1), false, ![2, 0, 3, 1, 4], ![0, 3, 3, 4, 4])
  | true, 3, 3 => ((1, 1), false, ![2, 0, 3, 4, 1], ![0, 3, 3, 3, 4])
  | true, 3, 4 => ((1, 1), false, ![2, 0, 3, 1, 4], ![0, 3, 3, 4, 4])
  | true, 4, 4 => ((1, 1), false, ![2, 0, 1, 3, 4], ![0, 3, 4, 4, 4])
  | _, _, _ => ((0, 0), false, 0, 0)

theorem shape_spec : ∀ p ∈ places, p.code = (shape p.vert p.fst p.snd).1 ∧
    p.far = (shape p.vert p.fst p.snd).2.1 ∧ p.site = (shape p.vert p.fst p.snd).2.2.1 ∧
      p.lineOf = (shape p.vert p.fst p.snd).2.2.2 := by
  decide +kernel

/-! ### The words as places -/

/-- The matrix of a factor for the propagators `S` and the letters `N`. -/
def facMat (S : Mom → Mat) (N : FormalTrace.Letter Mom → Mat) : Factor Mom → Mat
  | .site z => N z
  | .prop v => S v

/-- The matrices of the five sites of a place, for the matrices `N` of the letters. -/
def Place.mats (p : Place) (N : FormalTrace.Letter Mom → Mat) (E : Fin 3) (w : Fin 27)
    (j : Fin 5) : Mat :=
  N (![outerLetter E w 0, outerLetter E w 1, outerLetter E w 2, (p.pair E w).1, (p.pair E w).2]
    (p.site j))

theorem subWords_eq (S T : Mom → Mat) (N : FormalTrace.Letter Mom → Mat) (E : Fin 3) (w : Fin 27)
    (hS : ∀ i, S (line E i + inner) = S inner - S inner * T (line E i) * S (line E i + inner))
    (hT : ∀ i, N (.vec (line E i)) = T (line E i)) (p : Place) (hp : p ∈ places) :
    ((subWords E w p).map fun s => (s.1 : ℂ) * ((s.2.map (facMat S N)).prod).trace).sum =
      p.sign * ∑ b, betweenSign b p.code * five (p.mats N E w)
        (between S T (p.mom (line E)) (p.dir (line E)) (N (.idx 3)) b p.code) := by
  have h1 : line E 1 = line E 0 + inner :=
    (by decide : ∀ E, line E 1 = line E 0 + inner) E
  have h2 : line E 2 = line E 3 + inner :=
    (by decide : ∀ E, line E 2 = line E 3 + inner) E
  have hi : line E 1 - line E 0 = inner := by rw [h1]; abel
  obtain ⟨hc, hl, hs, hli⟩ := shape_spec p hp
  have hle : p.fst ≤ p.snd := (Finset.mem_filter.1 hp).2
  have hm : p.mom (line E) = fun j => if (shape p.vert p.fst p.snd).2.1 then
      line E ((shape p.vert p.fst p.snd).2.2.2 j) + inner else
        line E ((shape p.vert p.fst p.snd).2.2.2 j) := by
    funext j
    rw [Place.mom, hl, hli, hi]
  have hN : p.mats N E w = fun j => N (![outerLetter E w 0, outerLetter E w 1, outerLetter E w 2,
      (p.pair E w).1, (p.pair E w).2] ((shape p.vert p.fst p.snd).2.2.1 j)) := by
    funext j
    rw [Place.mats, hs]
  simp only [subWords, Place.inside, Place.seg, Place.around, Place.after, Place.dir, hN, hm, hc,
    hl, hi]
  generalize p.sign = σ
  generalize p.pair E w = q
  obtain ⟨x, y⟩ := q
  obtain ⟨vert, fst, snd, sw⟩ := p
  clear hc hl hs hli hp hm hN
  simp only at hle ⊢
  have h4 : (-1 : Fin 5) = 4 := rfl
  have key (i j : Fin 5) (X Z : Mat) :
      let a := line E i
      let b := line E j
      S inner * (T a * (S (a + inner) * (X * (S (b + inner) * Z)))) =
      S inner * (X * (S inner * Z)) - S inner * (X * (S inner * (T b * (S (b + inner) * Z)))) -
        S (a + inner) * (X * (S (b + inner) * Z)) := by
    intro a b
    have h5 := congrArg (· * (X * (S (b + inner) * Z))) (hS i)
    have h6 := congrArg (fun A => S inner * (X * (A * Z))) (hS j)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] at h5 h6
    rw [← h6, eq_sub_iff_add_eq, add_comm]
    exact eq_sub_iff_add_eq.1 h5
  cases vert <;> fin_cases fst <;> fin_cases snd
  all_goals try exact absurd hle (by decide)
  all_goals
    simp only [shape]
    simp [segment, subInside, facMat, hT, h1, h2, Matrix.mul_assoc, five_eq, between,
      betweenSign, h4]
  all_goals
    simp only [Matrix.trace_mul_comm (N (outerLetter E w 2)), Matrix.mul_assoc, true_or]
  all_goals
    simp only [key, Matrix.mul_sub, trace_sub]
    ring

end QED.FourLoop.LoopB.Link

end
