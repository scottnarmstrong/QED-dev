/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkPlaces

/-!
# Group IV(b): the sum over the places of the inner photon

* `self_place`, `vert_place`: the difference at a self-energy and at a vertex;
* `pair_sum`: **the sum over the thirty places** for one order of the insertions: the vertex terms
  cancel, and the ten loops `massOne` remain.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.TwoLoopSESector

namespace QED.FourLoop.LoopB.Link

open QED.DimReg.Frac (wordQ lineV Free Off)

theorem countF_two (q : ℕ) (z : FormalTrace.Letter Mom) (f : Factor Mom) (s : List (Factor Mom)) :
    countF q (.site z :: f :: s) = countF q [.site z] + countF q (f :: s) :=
  countF_append q [.site z] (f :: s)

/-- A word without inner photon whose lines are the three lines of the loop. -/
structure Fits (a b c : Mom) (t : List (Factor Mom)) : Prop where
  prop : ∀ v, .prop v ∈ t → v = a ∨ v = b ∨ v = c
  site : ∀ v, .site (.vec v) ∈ t → v 2 = 0 ∧ v 3 = 0
  pair : PairedF t
  free : countF 3 t = 0

theorem fit {a b c : Mom} {o₀ o₁ o₂ x y : FormalTrace.Letter Mom} (h : Letters o₀ o₁ o₂ x y)
    {t : List (Factor Mom)} (ht : ∀ f ∈ t, f = .prop a ∨ f = .prop b ∨ f = .prop c ∨
      f = .site o₀ ∨ f = .site o₁ ∨ f = .site o₂ ∨ f = .site x ∨ f = .site y)
    (hc : ∀ q, countF q t = countF q [.site o₀, .site o₁, .site o₂, .site x, .site y]) :
    Fits a b c t := by
  refine ⟨fun v hv => ?_, fun v hv => h.off v ?_, fun q => ?_, ?_⟩
  · simpa using ht _ hv
  · simpa [eq_comm] using ht _ hv
  · rw [hc]; exact h.pair q
  · rw [hc]; exact h.free

/-- Proves `Fits` for a concrete word. -/
macro "fits" h:term : tactic => `(tactic|
  exact fit $h (by simp) (fun q => by
    simp only [List.cons_append, List.nil_append, countF_prop, countF_two]; omega))

section Place

variable {d M : ℝ} (hM : 0 < M) (hd : Irr d) (hd0 : 0 < d) (hd1 : d ≠ 1) (E : Fin 3) (w : Fin 27)
  {a c : List (Factor Mom)}

theorem loop_off (E : Fin 3) {v : Mom} (h : v = line E 0 ∨ v = line E 3 ∨ v = line E 4) :
    v 2 = 0 := by
  rcases h with rfl | rfl | rfl <;> revert E <;> decide

theorem loop_free (M : ℝ) (E : Fin 3) {v : Mom} (h : v = line E 0 ∨ v = line E 3 ∨ v = line E 4) :
    (lineV M v)⁻¹ ∈ Free vecU (massU M) 2 := by
  rcases h with rfl | rfl | rfl
  · exact off_free (lineV_loop M E 0) (by revert E; decide)
  · exact off_free (lineV_loop M E 3) (by revert E; decide)
  · exact off_free (lineV_loop M E 4) (by revert E; decide)

theorem line_sub (E : Fin 3) : line E 1 - inner = line E 0 := by revert E; decide

theorem Fits.has (h : Fits (line E 0) (line E 3) (line E 4) (a ++ c)) :
    HasF (Off (L := 4) 2) a ∧ HasF (Off (L := 4) 2) c :=
  ⟨⟨fun v hv => (h.site v (List.mem_append_left _ hv)).1,
      fun v hv => loop_off E (h.prop v (List.mem_append_left _ hv))⟩,
    ⟨fun v hv => (h.site v (List.mem_append_right _ hv)).1,
      fun v hv => loop_off E (h.prop v (List.mem_append_right _ hv))⟩⟩

include hM in
theorem loop_ne (i : Fin 5) : lineV M (line E i) ≠ 0 := by
  rw [lineV_loop]; exact Frac.line_ne_zero (shell_lines hM).on _

include hM hd hd0 hd1

/-- **The difference at a self-energy.** -/
theorem self_place
    (h : Fits (line E 0) (line E 3) (line E 4) (a ++ .prop (line E 0) :: c)) :
    photonVal E w d M ((a ++ [.prop (line E 0)]) ++ .site (.idx 3) :: [.prop (line E 1)] ++
        .site (.idx 3) :: .prop (line E 0) :: c) -
      ((subInside inner [.prop (line E 1)]).map fun t => (t.1 : ℂ) * photonVal E w d M
        ((a ++ [.prop (line E 0)]) ++ .site (.idx 3) :: t.2 ++
          .site (.idx 3) :: .prop (line E 0) :: c)).sum =
    massWordVal E w d M (a ++ .prop (line E 0) :: .prop (line E 0) :: c) -
      vertVal E w d M (a ++ .prop (line E 0) :: c) := by
  have h' : Fits (line E 0) (line E 3) (line E 4)
      ((a ++ [.prop (line E 0)]) ++ .prop (line E 0) :: c) := by
    refine ⟨fun v hv => ?_, fun v hv => h.site v (by simpa using hv), fun q => ?_, ?_⟩
    · by_cases hv' : v = line E 0
      · exact .inl hv'
      · exact h.prop v (by simpa [hv'] using hv)
    · simpa [countF_append] using h.pair q
    · simpa [countF_append] using h.free
  have hq := line_sub E
  have hP : PairedF (a ++ c) := fun q => by simpa [countF_append] using h.pair q
  have h1 := Frac.value_self_sub (d := d) (shell_lines hM) hd hd0.ne' hd1 (tad M) (massU_twelve M)
    only_inner (front_free E w M (.inl rfl)) h'.has.1 h'.has.2 (n := 3)
    (fun v hv => loop_free M E (h'.prop v hv)) h'.pair h'.free (loop_ne hM E 1)
    (by rw [hq]; exact loop_off E (.inl rfl))
  have h2 := Frac.wordQ_ward (d := d) (loop_ne hM E 0) hP
  simp only [subInside, hq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one,
    one_mul, add_zero, List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
  refine h1.trans ?_
  rw [h2, massWordVal, vertVal, cM, cB, ← map_sub, ← map_sub]
  congr 1
  ring

/-- **The difference at a vertex.** -/
theorem vert_place {z : FormalTrace.Letter Mom}
    (h : Fits (line E 0) (line E 3) (line E 4) (a ++ .site z :: c))
    (i i' : Fin 5) :
    photonVal E w d M (a ++ .site (.idx 3) :: [.prop (line E i), .site z, .prop (line E i')] ++
        .site (.idx 3) :: c) -
      ((subInside inner [.prop (line E i), .site z, .prop (line E i')]).map fun t =>
        (t.1 : ℂ) * photonVal E w d M (a ++ .site (.idx 3) :: t.2 ++ .site (.idx 3) :: c)).sum =
    vertVal E w d M (a ++ .site z :: c) := by
  have hz : Has (Off (L := 4) 2) [z] := fun v hv => by
    rw [← List.mem_singleton.1 hv] at h
    exact (h.site v (by simp)).1
  have hc : HasF (Off (L := 4) 2) c :=
    ⟨fun v hv => h.has.2.1 v (List.mem_cons_of_mem _ hv),
      fun v hv => h.has.2.2 v (List.mem_cons_of_mem _ hv)⟩
  have h1 := Frac.value_vert_sub (d := d) (shell_lines hM) hd hd0.ne' hd1 (tad M) (massU_twelve M)
    only_inner (front_free E w M (.inl rfl)) h.has.1 hc (n := 3)
    (fun v hv => loop_free M E (h.prop v (by
      rcases List.mem_append.1 hv with hv | hv
      · exact List.mem_append_left _ hv
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hv)))) hz h.pair h.free
    (loop_ne hM E i) (loop_ne hM E i')
  simp only [subInside, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_neg,
    Int.cast_one, neg_one_mul, add_zero, List.append_assoc, List.cons_append,
    List.nil_append] at h1 ⊢
  rw [← neg_add, sub_neg_eq_add]
  exact h1

/-- The places of two insertions in five lines, and the inner photon around an outer one. -/
def configs : List (Bool × Fin 5 × Fin 5) := [
  (false, 0, 0), (false, 0, 1), (false, 0, 2), (false, 0, 3), (false, 0, 4), (false, 1, 1),
  (false, 1, 2), (false, 1, 3), (false, 1, 4), (false, 2, 2), (false, 2, 3), (false, 2, 4),
  (false, 3, 3), (false, 3, 4), (false, 4, 4),
  (true, 0, 0), (true, 0, 1), (true, 0, 2), (true, 0, 3), (true, 0, 4), (true, 1, 1),
  (true, 1, 2), (true, 1, 3), (true, 1, 4), (true, 2, 2), (true, 2, 3), (true, 2, 4),
  (true, 3, 3), (true, 3, 4), (true, 4, 4)]

/-- **The sum over the places** for one order of the insertions. -/
theorem pair_sum {x y : FormalTrace.Letter Mom} (h : Letters (outerLetter E w 0) (outerLetter E w 1)
    (outerLetter E w 2) x y) :
    (configs.map fun p => delta E w x y p.1 p.2.1 p.2.2 d M).sum =
      ((massOne (line E 0) (line E 3) (line E 4) (outerLetter E w 0) (outerLetter E w 1)
        (outerLetter E w 2) x y).map (massWordVal E w d M)).sum := by
  have self (a c) (h) := self_place hM hd hd0 hd1 E w (a := a) (c := c) h
  have vert (a c z) (h) (i i') := vert_place hM hd hd0 hd1 E w (a := a) (c := c) (z := z) h i i'
  have none (t : List (Factor Mom)) (g : List (Factor Mom) → ℂ) :
      g t - (([((1 : ℤ), t)] : List (ℤ × List (Factor Mom))).map fun t =>
        (t.1 : ℂ) * g t.2).sum = 0 := by simp
  have s00 : delta E w x y false 0 0 d M = massWordVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .site y, .prop (line E 0), .prop (line E 0), .site (outerLetter E w 0), .prop
    (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] -
    vertVal E w d M [.prop (line E 0), .site x, .prop (line E 0), .site y, .prop (line E 0),
    .site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
    .site (outerLetter E w 2)] := self [.prop (line E 0), .site x, .prop (line E 0), .site y]
    [.site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
    .site (outerLetter E w 2)] (by fits h)
  have s02 : delta E w x y false 0 2 d M = massWordVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .prop (line E 0), .site y, .prop (line E 0), .site (outerLetter E w 0), .prop
    (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] -
    vertVal E w d M [.prop (line E 0), .site x, .prop (line E 0), .site y, .prop (line E 0),
    .site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
    .site (outerLetter E w 2)] := self [.prop (line E 0), .site x] [.site y, .prop (line E 0),
    .site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
    .site (outerLetter E w 2)] (by fits h)
  have s03 : delta E w x y false 0 3 d M = massWordVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site y, .prop
    (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] -
    vertVal E w d M [.prop (line E 0), .site x, .prop (line E 0), .site (outerLetter E w 0),
    .prop (line E 3), .site y, .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
    .site (outerLetter E w 2)] := self [.prop (line E 0), .site x] [.site (outerLetter E w 0),
    .prop (line E 3), .site y, .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
    .site (outerLetter E w 2)] (by fits h)
  have s04 : delta E w x y false 0 4 d M = massWordVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site
    (outerLetter E w 1), .prop (line E 4), .site y, .prop (line E 4), .site (outerLetter E w 2)]
    - vertVal E w d M [.prop (line E 0), .site x, .prop (line E 0), .site (outerLetter E w 0),
    .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site y, .prop (line E 4),
    .site (outerLetter E w 2)] := self [.prop (line E 0), .site x] [.site (outerLetter E w 0),
    .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site y, .prop (line E 4),
    .site (outerLetter E w 2)] (by fits h)
  have s22 : delta E w x y false 2 2 d M = massWordVal E w d M [.prop (line E 0), .prop (line E 0),
    .site x, .prop (line E 0), .site y, .prop (line E 0), .site (outerLetter E w 0), .prop (line
    E 3), .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] - vertVal E w
    d M [.prop (line E 0), .site x, .prop (line E 0), .site y, .prop (line E 0), .site
    (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site
    (outerLetter E w 2)] := self [] [.site x, .prop (line E 0), .site y, .prop (line E 0), .site
    (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site
    (outerLetter E w 2)] (by fits h)
  have s23 : delta E w x y false 2 3 d M = massWordVal E w d M [.prop (line E 0), .prop (line E 0),
    .site x, .prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site y, .prop (line
    E 3), .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] - vertVal E w
    d M [.prop (line E 0), .site x, .prop (line E 0), .site (outerLetter E w 0), .prop (line E
    3), .site y, .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site
    (outerLetter E w 2)] := self [] [.site x, .prop (line E 0), .site (outerLetter E w 0), .prop
    (line E 3), .site y, .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site
    (outerLetter E w 2)] (by fits h)
  have s24 : delta E w x y false 2 4 d M = massWordVal E w d M [.prop (line E 0), .prop (line E 0),
    .site x, .prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E
    w 1), .prop (line E 4), .site y, .prop (line E 4), .site (outerLetter E w 2)] - vertVal E w
    d M [.prop (line E 0), .site x, .prop (line E 0), .site (outerLetter E w 0), .prop (line E
    3), .site (outerLetter E w 1), .prop (line E 4), .site y, .prop (line E 4), .site
    (outerLetter E w 2)] := self [] [.site x, .prop (line E 0), .site (outerLetter E w 0), .prop
    (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site y, .prop (line E 4), .site
    (outerLetter E w 2)] (by fits h)
  have s33 : delta E w x y false 3 3 d M = massWordVal E w d M [.prop (line E 0), .prop (line E 0),
    .site (outerLetter E w 0), .prop (line E 3), .site x, .prop (line E 3), .site y, .prop (line
    E 3), .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] - vertVal E w
    d M [.prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site x, .prop (line E
    3), .site y, .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site
    (outerLetter E w 2)] := self [] [.site (outerLetter E w 0), .prop (line E 3), .site x, .prop
    (line E 3), .site y, .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site
    (outerLetter E w 2)] (by fits h)
  have s34 : delta E w x y false 3 4 d M = massWordVal E w d M [.prop (line E 0), .prop (line E 0),
    .site (outerLetter E w 0), .prop (line E 3), .site x, .prop (line E 3), .site (outerLetter E
    w 1), .prop (line E 4), .site y, .prop (line E 4), .site (outerLetter E w 2)] - vertVal E w
    d M [.prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site x, .prop (line E
    3), .site (outerLetter E w 1), .prop (line E 4), .site y, .prop (line E 4), .site
    (outerLetter E w 2)] := self [] [.site (outerLetter E w 0), .prop (line E 3), .site x, .prop
    (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site y, .prop (line E 4), .site
    (outerLetter E w 2)] (by fits h)
  have s44 : delta E w x y false 4 4 d M = massWordVal E w d M [.prop (line E 0), .prop (line E 0),
    .site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
    .site x, .prop (line E 4), .site y, .prop (line E 4), .site (outerLetter E w 2)] - vertVal E
    w d M [.prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w
    1), .prop (line E 4), .site x, .prop (line E 4), .site y, .prop (line E 4), .site
    (outerLetter E w 2)] := self [] [.site (outerLetter E w 0), .prop (line E 3), .site
    (outerLetter E w 1), .prop (line E 4), .site x, .prop (line E 4), .site y, .prop (line E 4),
    .site (outerLetter E w 2)] (by fits h)
  have vf01 : delta E w x y false 0 1 d M = vertVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .site y, .prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site
    (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0),
    .site x, .prop (line E 0)] [.prop (line E 0), .site (outerLetter E w 0), .prop (line E 3),
    .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] y (by fits h) 1 1
  have vf12 : delta E w x y false 1 2 d M = vertVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .site y, .prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site
    (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0)]
    [.prop (line E 0), .site y, .prop (line E 0), .site (outerLetter E w 0), .prop (line E 3),
    .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] x (by fits h) 1 1
  have vf13 : delta E w x y false 1 3 d M = vertVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site y, .prop (line E 3), .site
    (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0)]
    [.prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site y, .prop (line E 3),
    .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] x (by fits h) 1 1
  have vf14 : delta E w x y false 1 4 d M = vertVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop
    (line E 4), .site y, .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0)]
    [.prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1),
    .prop (line E 4), .site y, .prop (line E 4), .site (outerLetter E w 2)] x (by fits h) 1 1
  have vt00 : delta E w x y true 0 0 d M = vertVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .site y, .prop (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site
    (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0),
    .site x, .prop (line E 0), .site y, .prop (line E 0)] [.prop (line E 3), .site (outerLetter
    E w 1), .prop (line E 4), .site (outerLetter E w 2)] (outerLetter E w 0) (by fits h) 1 2
  have vt03 : delta E w x y true 0 3 d M = vertVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site y, .prop (line E 3), .site
    (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0),
    .site x, .prop (line E 0)] [.prop (line E 3), .site y, .prop (line E 3), .site (outerLetter
    E w 1), .prop (line E 4), .site (outerLetter E w 2)] (outerLetter E w 0) (by fits h) 1 2
  have vt04 : delta E w x y true 0 4 d M = vertVal E w d M [.prop (line E 0), .site x, .prop
    (line E 0), .site (outerLetter E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop
    (line E 4), .site y, .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0),
    .site x, .prop (line E 0)] [.prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
    .site y, .prop (line E 4), .site (outerLetter E w 2)] (outerLetter E w 0) (by fits h) 1 2
  have vt33 : delta E w x y true 3 3 d M = vertVal E w d M [.prop (line E 0), .site (outerLetter
    E w 0), .prop (line E 3), .site x, .prop (line E 3), .site y, .prop (line E 3), .site
    (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0)]
    [.prop (line E 3), .site x, .prop (line E 3), .site y, .prop (line E 3), .site (outerLetter
    E w 1), .prop (line E 4), .site (outerLetter E w 2)] (outerLetter E w 0) (by fits h) 1 2
  have vt34 : delta E w x y true 3 4 d M = vertVal E w d M [.prop (line E 0), .site (outerLetter
    E w 0), .prop (line E 3), .site x, .prop (line E 3), .site (outerLetter E w 1), .prop (line
    E 4), .site y, .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0)]
    [.prop (line E 3), .site x, .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
    .site y, .prop (line E 4), .site (outerLetter E w 2)] (outerLetter E w 0) (by fits h) 1 2
  have vt44 : delta E w x y true 4 4 d M = vertVal E w d M [.prop (line E 0), .site (outerLetter
    E w 0), .prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site x, .prop (line
    E 4), .site y, .prop (line E 4), .site (outerLetter E w 2)] := vert [.prop (line E 0)]
    [.prop (line E 3), .site (outerLetter E w 1), .prop (line E 4), .site x, .prop (line E 4),
    .site y, .prop (line E 4), .site (outerLetter E w 2)] (outerLetter E w 0) (by fits h) 1 2
  have nf11 : delta E w x y false 1 1 d M = 0 := none (insideL E w x y false 1 1) fun t =>
    photonVal E w d M (aroundL E w x y false 1 1 t)
  have nt01 : delta E w x y true 0 1 d M = 0 := none (insideL E w x y true 0 1) fun t =>
    photonVal E w d M (aroundL E w x y true 0 1 t)
  have nt02 : delta E w x y true 0 2 d M = 0 := none (insideL E w x y true 0 2) fun t =>
    photonVal E w d M (aroundL E w x y true 0 2 t)
  have nt11 : delta E w x y true 1 1 d M = 0 := none (insideL E w x y true 1 1) fun t =>
    photonVal E w d M (aroundL E w x y true 1 1 t)
  have nt12 : delta E w x y true 1 2 d M = 0 := none (insideL E w x y true 1 2) fun t =>
    photonVal E w d M (aroundL E w x y true 1 2 t)
  have nt13 : delta E w x y true 1 3 d M = 0 := none (insideL E w x y true 1 3) fun t =>
    photonVal E w d M (aroundL E w x y true 1 3 t)
  have nt14 : delta E w x y true 1 4 d M = 0 := none (insideL E w x y true 1 4) fun t =>
    photonVal E w d M (aroundL E w x y true 1 4 t)
  have nt22 : delta E w x y true 2 2 d M = 0 := none (insideL E w x y true 2 2) fun t =>
    photonVal E w d M (aroundL E w x y true 2 2 t)
  have nt23 : delta E w x y true 2 3 d M = 0 := none (insideL E w x y true 2 3) fun t =>
    photonVal E w d M (aroundL E w x y true 2 3 t)
  have nt24 : delta E w x y true 2 4 d M = 0 := none (insideL E w x y true 2 4) fun t =>
    photonVal E w d M (aroundL E w x y true 2 4 t)
  simp only [configs, massOne, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    s00, s02, s03, s04, s22, s23, s24, s33, s34, s44, vf01, vf12, vf13, vf14, vt00, vt03, vt04,
    vt33, vt34, vt44, nf11, nt01, nt02, nt11, nt12, nt13, nt14, nt22, nt23, nt24]
  ring

end Place

end QED.FourLoop.LoopB.Link

end
