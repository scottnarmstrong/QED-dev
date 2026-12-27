/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracDiv
public import QED.FourLoop.LoopB.LinkPlaceSum

/-!
# Group IV(b): the three arrangements of a loop with a mass insertion

The loop has the lines `a`, `b`, `c`, and the arrangements read it from different lines, with the
mass insertion on the first line. The sign of the two insertions `x`, `y` depends on the start.

* `massAll`: the thirty loops that are read from `a`, with a mass insertion in any propagator;
* `loop_sum`: **the three arrangements together give the loops `massAll`**, for each function of the
  words that is invariant under rotations and for which the sum over all places of one insertion
  is zero;
* `massWordVal_rot`, `massWordVal_inserts`: the values have these properties, the second one by
  integration by parts in the momentum of the loop.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.TwoLoopSESector

namespace QED.FourLoop.LoopB.Link

open QED.DimReg.Frac (wordQ lineV Free Off inserts)

/-! ### Words -/

section Words

variable (a b c : Mom) (o₀ o₁ o₂ x y : FormalTrace.Letter Mom)

/-- The thirty loops with a mass insertion, read from the line `a`. -/
def massAll : List (List (Factor Mom)) := [
  [.prop a, .prop a, .site x, .prop a, .site y, .prop a, .site o₀, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .prop a, .site y, .prop a, .site o₀, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site y, .prop a, .prop a, .site o₀, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site y, .prop a, .site o₀, .prop b, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site y, .prop a, .site o₀, .prop b, .site o₁, .prop c, .prop c,
    .site o₂],
  [.prop a, .prop a, .site x, .prop a, .site o₀, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .prop a, .site o₀, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site o₀, .prop b, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site o₀, .prop b, .site y, .prop b, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site o₀, .prop b, .site y, .prop b, .site o₁, .prop c, .prop c,
    .site o₂],
  [.prop a, .prop a, .site x, .prop a, .site o₀, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .prop a, .site o₀, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site o₀, .prop b, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site o₀, .prop b, .site o₁, .prop c, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site o₀, .prop b, .site o₁, .prop c, .site y, .prop c, .prop c,
    .site o₂],
  [.prop a, .prop a, .site o₀, .prop b, .site x, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .prop b, .site x, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .site y, .prop b, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .site y, .prop b, .site o₁, .prop c, .prop c,
    .site o₂],
  [.prop a, .prop a, .site o₀, .prop b, .site x, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .prop b, .site x, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .site o₁, .prop c, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .site o₁, .prop c, .site y, .prop c, .prop c,
    .site o₂],
  [.prop a, .prop a, .site o₀, .prop b, .site o₁, .prop c, .site x, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .prop b, .site o₁, .prop c, .site x, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site o₁, .prop c, .prop c, .site x, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site o₁, .prop c, .site x, .prop c, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site o₁, .prop c, .site x, .prop c, .site y, .prop c, .prop c,
    .site o₂]]

/-- The ten loops with the mass insertion on `b`, for the reading from `b`, turned to `a`. -/
def massTwo : List (List (Factor Mom)) := [
  [.prop a, .site o₀, .prop b, .prop b, .site x, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .prop b, .site y, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .site y, .prop b, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .prop b, .site x, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .prop b, .site o₁, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site y, .prop a, .site o₀, .prop b, .prop b, .site x, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site y, .prop a, .site o₀, .prop b, .site x, .prop b, .prop b, .site o₁, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .prop b, .site o₁, .prop c, .site x, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site y, .prop a, .site o₀, .prop b, .prop b, .site o₁, .prop c, .site x, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site y, .prop a, .site o₀, .prop b, .prop b, .site o₁, .prop c,
    .site o₂]]

/-- The ten loops with the mass insertion on `c`, for the reading from `c`, turned to `a`. -/
def massThree : List (List (Factor Mom)) := [
  [.prop a, .site o₀, .prop b, .site o₁, .prop c, .prop c, .site x, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site o₁, .prop c, .site x, .prop c, .prop c, .site y, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site o₁, .prop c, .site x, .prop c, .site y, .prop c, .prop c,
    .site o₂],
  [.prop a, .site y, .prop a, .site o₀, .prop b, .site o₁, .prop c, .prop c, .site x, .prop c,
    .site o₂],
  [.prop a, .site y, .prop a, .site o₀, .prop b, .site o₁, .prop c, .site x, .prop c, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site y, .prop b, .site o₁, .prop c, .prop c, .site x, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site y, .prop b, .site o₁, .prop c, .site x, .prop c, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site y, .prop a, .site o₀, .prop b, .site o₁, .prop c, .prop c,
    .site o₂],
  [.prop a, .site x, .prop a, .site o₀, .prop b, .site y, .prop b, .site o₁, .prop c, .prop c,
    .site o₂],
  [.prop a, .site o₀, .prop b, .site x, .prop b, .site y, .prop b, .site o₁, .prop c, .prop c,
    .site o₂]]

end Words

section Loop

variable {a b c : Mom} {o₀ o₁ o₂ x y : FormalTrace.Letter Mom} (h : Letters o₀ o₁ o₂ x y)
  {F : List (Factor Mom) → ℂ}
  (rot : ∀ s t, Fits a b c (s ++ t) → F (s ++ t) = F (t ++ s))

include h rot

theorem sum_two : ((massOne b c a o₁ o₂ o₀ x y).map F).sum =
    ((massTwo a b c o₀ o₁ o₂ x y).map F).sum := by
  have e0 := rot [.prop b, .prop b, .site x, .prop b, .site y, .prop b, .site o₁, .prop c, .site
    o₂] [.prop a, .site o₀] (by fits h)
  have e1 := rot [.prop b, .site x, .prop b, .prop b, .site y, .prop b, .site o₁, .prop c, .site
    o₂] [.prop a, .site o₀] (by fits h)
  have e2 := rot [.prop b, .site x, .prop b, .site y, .prop b, .prop b, .site o₁, .prop c, .site
    o₂] [.prop a, .site o₀] (by fits h)
  have e3 := rot [.prop b, .prop b, .site x, .prop b, .site o₁, .prop c, .site y, .prop c, .site
    o₂] [.prop a, .site o₀] (by fits h)
  have e4 := rot [.prop b, .site x, .prop b, .prop b, .site o₁, .prop c, .site y, .prop c, .site
    o₂] [.prop a, .site o₀] (by fits h)
  have e5 := rot [.prop b, .prop b, .site x, .prop b, .site o₁, .prop c, .site o₂] [.prop a, .site
    y, .prop a, .site o₀] (by fits h)
  have e6 := rot [.prop b, .site x, .prop b, .prop b, .site o₁, .prop c, .site o₂] [.prop a, .site
    y, .prop a, .site o₀] (by fits h)
  have e7 := rot [.prop b, .prop b, .site o₁, .prop c, .site x, .prop c, .site y, .prop c, .site
    o₂] [.prop a, .site o₀] (by fits h)
  have e8 := rot [.prop b, .prop b, .site o₁, .prop c, .site x, .prop c, .site o₂] [.prop a, .site
    y, .prop a, .site o₀] (by fits h)
  have e9 := rot [.prop b, .prop b, .site o₁, .prop c, .site o₂] [.prop a, .site x, .prop a, .site
    y, .prop a, .site o₀] (by fits h)
  simp only [List.cons_append, List.nil_append] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [massOne, massTwo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]

theorem sum_three : ((massOne c a b o₂ o₀ o₁ x y).map F).sum =
    ((massThree a b c o₀ o₁ o₂ x y).map F).sum := by
  have e0 := rot [.prop c, .prop c, .site x, .prop c, .site y, .prop c, .site o₂] [.prop a, .site
    o₀, .prop b, .site o₁] (by fits h)
  have e1 := rot [.prop c, .site x, .prop c, .prop c, .site y, .prop c, .site o₂] [.prop a, .site
    o₀, .prop b, .site o₁] (by fits h)
  have e2 := rot [.prop c, .site x, .prop c, .site y, .prop c, .prop c, .site o₂] [.prop a, .site
    o₀, .prop b, .site o₁] (by fits h)
  have e3 := rot [.prop c, .prop c, .site x, .prop c, .site o₂] [.prop a, .site y, .prop a, .site
    o₀, .prop b, .site o₁] (by fits h)
  have e4 := rot [.prop c, .site x, .prop c, .prop c, .site o₂] [.prop a, .site y, .prop a, .site
    o₀, .prop b, .site o₁] (by fits h)
  have e5 := rot [.prop c, .prop c, .site x, .prop c, .site o₂] [.prop a, .site o₀, .prop b, .site
    y, .prop b, .site o₁] (by fits h)
  have e6 := rot [.prop c, .site x, .prop c, .prop c, .site o₂] [.prop a, .site o₀, .prop b, .site
    y, .prop b, .site o₁] (by fits h)
  have e7 := rot [.prop c, .prop c, .site o₂] [.prop a, .site x, .prop a, .site y, .prop a, .site
    o₀, .prop b, .site o₁] (by fits h)
  have e8 := rot [.prop c, .prop c, .site o₂] [.prop a, .site x, .prop a, .site o₀, .prop b, .site
    y, .prop b, .site o₁] (by fits h)
  have e9 := rot [.prop c, .prop c, .site o₂] [.prop a, .site o₀, .prop b, .site x, .prop b, .site
    y, .prop b, .site o₁] (by fits h)
  simp only [List.cons_append, List.nil_append] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp only [massOne, massThree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]

/-- **The three arrangements** give all mass insertions of one loop. -/
theorem loop_sum (ins : ∀ z s, Fits a b c (.site z :: s) →
    ((inserts z s).map fun t => F t.2).sum = 0) :
    (((massOne a b c o₀ o₁ o₂ x y).map F).sum - ((massOne a b c o₀ o₁ o₂ y x).map F).sum) +
      (((massOne b c a o₁ o₂ o₀ x y).map F).sum - ((massOne b c a o₁ o₂ o₀ y x).map F).sum) +
      (((massOne c a b o₂ o₀ o₁ x y).map F).sum - ((massOne c a b o₂ o₀ o₁ y x).map F).sum) =
    ((massAll a b c o₀ o₁ o₂ x y).map F).sum - ((massAll a b c o₀ o₁ o₂ y x).map F).sum := by
  rw [sum_two h rot, sum_three h rot, sum_two h.swap rot, sum_three h.swap rot]
  have p0 := ins y [.prop a, .site x, .prop a, .site o₀, .prop b, .prop b, .site o₁, .prop c,
    .site o₂] (by fits h)
  have q0 := ins x [.prop a, .site y, .prop a, .site o₀, .prop b, .prop b, .site o₁, .prop c,
    .site o₂] (by fits h)
  have p1 := ins y [.prop a, .site o₀, .prop b, .site o₁, .prop c, .prop c, .site x, .prop c,
    .site o₂] (by fits h)
  have q1 := ins x [.prop a, .site o₀, .prop b, .site o₁, .prop c, .prop c, .site y, .prop c,
    .site o₂] (by fits h)
  have p2 := ins y [.prop a, .site o₀, .prop b, .site o₁, .prop c, .site x, .prop c, .prop c,
    .site o₂] (by fits h)
  have q2 := ins x [.prop a, .site o₀, .prop b, .site o₁, .prop c, .site y, .prop c, .prop c,
    .site o₂] (by fits h)
  simp only [inserts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at p0 q0 p1 q1 p2 q2
  simp only [massOne, massTwo, massThree, massAll, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  linear_combination -2 * p0 + 2 * q0 + 2 * p1 - 2 * q1 + 2 * p2 - 2 * q2

end Loop

/-! ### The values -/

theorem mem_inserts {z : FormalTrace.Letter Mom} {s : List (Factor Mom)} :
    ∀ t ∈ inserts z s, .prop t.1 ∈ s := by
  induction s with
  | nil => simp [inserts]
  | cons f s ih =>
    rcases f with f | v
    · intro t ht
      obtain ⟨t', h1, rfl⟩ := List.mem_map.1 ht
      exact List.mem_cons_of_mem _ (ih t' h1)
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact List.mem_cons_self
      · obtain ⟨t', h1, rfl⟩ := List.mem_map.1 ht
        exact List.mem_cons_of_mem _ (ih t' h1)

section Values

variable {d M : ℝ} (hM : 0 < M) (hd : Irr d) (E : Fin 3) (w : Fin 27)

theorem massWordVal_rot (s t : List (Factor Mom))
    (h : Fits (line E 0) (line E 3) (line E 4) (s ++ t)) :
    massWordVal E w d M (s ++ t) = massWordVal E w d M (t ++ s) := by
  rw [massWordVal, massWordVal, Frac.wordQ_append_comm h.pair]

theorem cM_free (d M : ℝ) : cM d M ∈ Free vecU (massU M) 3 := by
  have h1 : (lineU M 3)⁻¹ ∈ Free vecU (massU M) 3 := Frac.inv_free (vecU_eq_zero (by decide))
  have h2 : (lineU M 12)⁻¹ ∈ Free vecU (massU M) 3 := Frac.inv_free (vecU_eq_zero (by decide))
  have h3 (r : ℝ) : algebraMap ℝ (Frac.Fld 4) r ∈ Free vecU (massU M) 3 :=
    Subalgebra.algebraMap_mem _ r
  exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (h3 _) (Subalgebra.mul_mem _ h1 h2))
    (Subalgebra.mul_mem _ (h3 _) (Subalgebra.add_mem _ (Subalgebra.mul_mem _ (h3 _)
      (Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ h2 2)))
        (Subalgebra.mul_mem _ (h3 _) (Subalgebra.pow_mem _ h2 2))))

include hM hd in
/-- **The sum over all places of one insertion** is a total derivative in the loop momentum. -/
theorem massWordVal_inserts (z : FormalTrace.Letter Mom) (s : List (Factor Mom))
    (h : Fits (line E 0) (line E 3) (line E 4) (.site z :: s)) :
    ((inserts z s).map fun t => massWordVal E w d M t.2).sum = 0 := by
  have hs : ∀ v, .prop v ∈ s → v = line E 0 ∨ v = line E 3 ∨ v = line E 4 := fun v hv =>
    h.prop v (List.mem_cons_of_mem _ hv)
  have h1 := Frac.value_inserts (d := d) (shell_lines hM) hd 3
    (Subalgebra.mul_mem _ (front_free E w M (.inr rfl)) (cM_free d M)) z s h.pair
    (fun v hv => (h.site v (by simp [hv])).2)
    (fun v hv => (h.site v (List.mem_cons_of_mem _ hv)).2) (M := M) fun v hv => by
      have h2 (i : Fin 5) : (lineV M (line E i))⁻¹ ∈ Frac.reg vecU (massU M) Set.univ := by
        rw [lineV_loop]; exact Frac.line_inv_mem (shell_lines hM).on (Set.mem_univ _)
      rcases hs v hv with rfl | rfl | rfl <;> exact h2 _
  rw [← h1, ← List.sum_map_mul_left, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have h3 : t.1 3 = 1 := by
    have h4 : ∀ E, line E 0 3 = 1 ∧ line E 3 3 = 1 ∧ line E 4 3 = 1 := by decide
    rcases hs _ (mem_inserts t ht) with h5 | h5 | h5 <;> rw [h5]
    exacts [(h4 E).1, (h4 E).2.1, (h4 E).2.2]
  change _ = valueU d M (front E w M * cM d M * ((t.1 3 : ℤ) * wordQ d M t.2))
  rw [h3, Int.cast_one, one_mul]
  rfl

end Values

end QED.FourLoop.LoopB.Link

end
