/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkExchange
public import QED.FourLoop.SetThree.Num.Statement

/-!
# Group IV(b): the subtraction does not change the combination of values

* `arrangement_sum`: the values of the diagrams minus those of the subtracted products, for one
  arrangement, are the loops `massOne`;
* `arrangements`: the three arrangements together are the loops of `massPlaces`;
* `subAt_eq_bareAt`: **the two combinations of values are equal.**
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.TwoLoopSESector
open QED.FourLoop.SetThree.Num (Dims)

namespace QED.FourLoop.LoopB.Link

open QED.DimReg.Frac (wordQ lineV Free Off reg)

instance decLetter : DecidableEq (FormalTrace.Letter Mom)
  | .vec v, .vec w => decidable_of_iff (v = w) ⟨congrArg _, FormalTrace.Letter.vec.inj⟩
  | .idx q, .idx r => decidable_of_iff (q = r) ⟨congrArg _, FormalTrace.Letter.idx.inj⟩
  | .vec _, .idx _ => .isFalse (by simp)
  | .idx _, .vec _ => .isFalse (by simp)

/-! ### The sums over the places -/

/-- A place from its parts. -/
def mkPlace (s : Bool) (q : Bool × Fin 5 × Fin 5) : Place := ⟨q.1, q.2.1, q.2.2, s⟩

/-- A sum over the places as a sum over a list, for the two orders of the insertions. -/
theorem places_sum (g : Place → ℂ) : ∑ p ∈ places, g p =
    (configs.map fun q => g ⟨q.1, q.2.1, q.2.2, false⟩).sum +
      (configs.map fun q => g ⟨q.1, q.2.1, q.2.2, true⟩).sum := by
  have h1 : places = (configs.map (mkPlace false) ++ configs.map (mkPlace true)).toFinset := by
    decide +kernel
  have h2 : (configs.map (mkPlace false) ++ configs.map (mkPlace true)).Nodup := by decide +kernel
  rw [h1, List.sum_toFinset _ h2, List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

/-- The places of the insertions and of the mass insertion. -/
def massConfigs : List (Fin 3 × Fin 3 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)].flatMap fun q =>
    [0, 1, 2, 3, 4].map fun i => (q.1, q.2, i)

/-- A place of the mass insertion from its parts. -/
def mkMass (s : Bool) (q : Fin 3 × Fin 3 × Fin 5) : MassPlace := ⟨q.1, q.2.1, q.2.2, s⟩

theorem massPlaces_sum (g : MassPlace → ℂ) : ∑ p ∈ massPlaces, g p =
    (massConfigs.map fun q => g ⟨q.1, q.2.1, q.2.2, false⟩).sum +
      (massConfigs.map fun q => g ⟨q.1, q.2.1, q.2.2, true⟩).sum := by
  have h1 : massPlaces =
      (massConfigs.map (mkMass false) ++ massConfigs.map (mkMass true)).toFinset := by
    decide +kernel
  have h2 : (massConfigs.map (mkMass false) ++ massConfigs.map (mkMass true)).Nodup := by
    decide +kernel
  rw [h1, List.sum_toFinset _ h2, List.map_append, List.sum_append, List.map_map, List.map_map]
  rfl

/-- The thirty loops of the arrangement `0` for a word of the electron line. -/
def loops (w : Fin 27) (x y : FormalTrace.Letter Mom) : List (List (Factor Mom)) :=
  massAll (line 0 0) (line 0 3) (line 0 4) (outerLetter 0 w 0) (outerLetter 0 w 1)
    (outerLetter 0 w 2) x y

/-- **The sum over `massPlaces`** in the loops `massAll`. -/
theorem massWord_sum (w : Fin 27) (F : List (Factor Mom) → ℂ) :
    ∑ p ∈ massPlaces, p.sign * F (massWord w p) =
      ((loops w (wordLetter 0 w 3) (wordLetter 0 w 4)).map F).sum -
        ((loops w (wordLetter 0 w 4) (wordLetter 0 w 3)).map F).sum := by
  have h1 : massConfigs.map (fun q => massWord w ⟨q.1, q.2.1, q.2.2, false⟩) =
      loops w (wordLetter 0 w 3) (wordLetter 0 w 4) := rfl
  have h2 : massConfigs.map (fun q => massWord w ⟨q.1, q.2.1, q.2.2, true⟩) =
      loops w (wordLetter 0 w 4) (wordLetter 0 w 3) := rfl
  have h3 (l : List (Fin 3 × Fin 3 × Fin 5)) (f : Fin 3 × Fin 3 × Fin 5 → ℂ) :
      (l.map fun q => -1 * f q).sum = -(l.map f).sum := by
    rw [List.sum_map_mul_left, neg_one_mul]
  rw [massPlaces_sum, ← h1, ← h2, List.map_map, List.map_map, sub_eq_add_neg, ← h3]
  congr 2
  · refine List.map_congr_left fun q _ => ?_
    simp [MassPlace.sign]
  · refine List.map_congr_left fun q _ => ?_
    simp [MassPlace.sign]

/-! ### The lines of the words -/

theorem segment_prop {u v : Mom} {x y : FormalTrace.Letter Mom} {f s : Bool}
    (h : .prop v ∈ segment u x y f s) : v = u := by
  cases f <;> cases s <;> simpa [segment] using h

theorem inside_prop (E : Fin 3) (w : Fin 27) (p : Place) {v : Mom}
    (h : .prop v ∈ p.inside E w) : ∃ i, v = line E i := by
  rw [Place.inside] at h
  split_ifs at h
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at h
    rcases h with h | h <;> exact ⟨_, segment_prop h⟩
  · exact ⟨_, segment_prop h⟩

theorem around_prop (E : Fin 3) (w : Fin 27) (p : Place) {t : List (Factor Mom)} {v : Mom}
    (h : .prop v ∈ p.around E w t) : .prop v ∈ t ∨ ∃ i, v = line E i := by
  rw [Place.around, Place.after] at h
  split_ifs at h <;>
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, or_false,
      List.not_mem_nil] at h
  · rcases h with (h | h) | h | h
    · exact .inr ⟨_, segment_prop h⟩
    · exact .inl h
    · exact .inr ⟨_, segment_prop h⟩
    · exact .inr ⟨_, segment_prop h⟩
  · rcases h with (h | h) | (h | h) | h
    · exact .inr ⟨_, segment_prop h⟩
    · exact .inl h
    · exact .inr ⟨_, segment_prop h⟩
    · exact .inr ⟨_, segment_prop h⟩
    · exact .inr ⟨_, segment_prop h⟩

theorem subInside_prop (k : Mom) (s : List (Factor Mom)) :
    ∀ t ∈ subInside k s, ∀ v, .prop v ∈ t.2 → v = k ∨ .prop v ∈ s := by
  intro t ht v hv
  unfold subInside at ht
  split at ht
  · simp only [List.mem_singleton] at ht
    subst ht
    simp only [List.mem_cons, Factor.prop.injEq, reduceCtorEq, List.not_mem_nil, false_or,
      or_false] at hv ⊢
    tauto
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      simp only [List.mem_cons, Factor.prop.injEq, reduceCtorEq, List.not_mem_nil, false_or,
        or_false] at hv ⊢ <;> tauto
  · simp only [List.mem_singleton] at ht
    subst ht
    exact .inr hv

/-! ### One arrangement -/

section Arrangement

variable {d M : ℝ} (hM : 0 < M) (hd : Irr d) (hd0 : 0 < d) (w : Fin 27)

include hM hd hd0

/-- The values at one place. -/
theorem place_delta (E : Fin 3) (p : Place) :
    p.sign * wordValue E w d M (powers E (bareWord E w p)) (bareWord E w p) -
      ((subWords E w p).map fun s => (s.1 : ℂ) * wordValueX E w d M (powersX E s.2) s.2).sum =
    p.sign * delta E w (p.pair E w).1 (p.pair E w).2 p.vert p.fst p.snd d M := by
  have h1 : wordValue E w d M (powers E (bareWord E w p)) (bareWord E w p) =
      photonVal E w d M (bareWord E w p) :=
    wordValue_bare hM hd hd0 E w fun v hv =>
      (around_prop E w p hv).elim (inside_prop E w p) id
  have h2 : ((subWords E w p).map fun s => (s.1 : ℂ) * wordValueX E w d M (powersX E s.2) s.2).sum =
      p.sign * ((subInside inner (p.inside E w)).map fun t =>
        (t.1 : ℂ) * photonVal E w d M (p.around E w t.2)).sum := by
    rw [← List.sum_map_mul_left, subWords, List.map_map]
    refine congrArg _ (List.map_congr_left fun t ht => ?_)
    have h3 := wordValueX_sub hM hd hd0 E w (s := p.around E w t.2) fun v hv => by
      have h4 : (∃ i, v = line E i) → ∃ i, v = momX E i := fun ⟨i, hi⟩ =>
        ⟨i.castSucc, by rw [hi, momX, Fin.snoc_castSucc (α := fun _ => Mom)]⟩
      rcases around_prop E w p hv with hv | hv
      · rcases subInside_prop _ _ t ht v hv with hv | hv
        · exact ⟨Fin.last 5, by rw [hv, momX, Fin.snoc_last (α := fun _ => Mom)]⟩
        · exact h4 (inside_prop E w p hv)
      · exact h4 hv
    simp only [Function.comp_apply, h3, Int.cast_mul, photonVal]
    ring
  rw [h1, h2, ← mul_sub]
  rfl

/-- **One arrangement**: the diagrams minus the subtracted products. -/
theorem arrangement_sum (hd1 : d ≠ 1) (E : Fin 3) :
    ∑ p ∈ places, p.sign * wordValue E w d M (powers E (bareWord E w p)) (bareWord E w p) -
      ∑ p ∈ places, ((subWords E w p).map fun s =>
        (s.1 : ℂ) * wordValueX E w d M (powersX E s.2) s.2).sum =
    ((massOne (line E 0) (line E 3) (line E 4) (outerLetter E w 0) (outerLetter E w 1)
        (outerLetter E w 2) (wordLetter E w 3) (wordLetter E w 4)).map (massWordVal E w d M)).sum -
      ((massOne (line E 0) (line E 3) (line E 4) (outerLetter E w 0) (outerLetter E w 1)
        (outerLetter E w 2) (wordLetter E w 4) (wordLetter E w 3)).map
          (massWordVal E w d M)).sum := by
  have h := letters_word E w
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun p _ => place_delta hM hd hd0 w E p,
    places_sum, ← pair_sum hM hd hd0 hd1 E w h, ← pair_sum hM hd hd0 hd1 E w h.swap,
    sub_eq_add_neg, ← neg_one_mul, ← List.sum_map_mul_left]
  congr 2
  · refine List.map_congr_left fun q _ => ?_
    simp [Place.sign, Place.pair]
  · refine List.map_congr_left fun q _ => ?_
    simp [Place.sign, Place.pair]

/-! ### The three arrangements -/

theorem arrangements (hd1 : d ≠ 1) :
    ∑ E : Fin 3, (∑ p ∈ places,
        p.sign * wordValue E w d M (powers E (bareWord E w p)) (bareWord E w p) -
      ∑ p ∈ places, ((subWords E w p).map fun s =>
        (s.1 : ℂ) * wordValueX E w d M (powersX E s.2) s.2).sum) =
    ((loops w (wordLetter 0 w 3) (wordLetter 0 w 4)).map (massWordVal 0 w d M)).sum -
      ((loops w (wordLetter 0 w 4) (wordLetter 0 w 3)).map (massWordVal 0 w d M)).sum := by
  have key := loop_sum (letters_word 0 w) (massWordVal_rot (d := d) (M := M) 0 w)
    (massWordVal_inserts hM hd 0 w)
  rw [Fin.sum_univ_three, arrangement_sum hM hd hd0 w hd1 0, arrangement_sum hM hd hd0 w hd1 1,
    arrangement_sum hM hd hd0 w hd1 2]
  refine Eq.trans ?_ key
  have one : massWordVal 1 w d M = massWordVal 0 w d M := rfl
  have l1 : line 1 0 = line 0 3 ∧ line 1 3 = line 0 4 ∧ line 1 4 = line 0 0 := by decide
  have o1 : ∀ w, outerLetter 1 w 0 = outerLetter 0 w 1 ∧ outerLetter 1 w 1 = outerLetter 0 w 2 ∧
      outerLetter 1 w 2 = outerLetter 0 w 0 ∧ wordLetter 1 w 3 = wordLetter 0 w 3 ∧
        wordLetter 1 w 4 = wordLetter 0 w 4 := by decide
  have l2 : exch (line 2 0) = line 0 4 ∧ exch (line 2 3) = line 0 0 ∧
      exch (line 2 4) = line 0 3 := by decide
  have o2 : ∀ w, (outerLetter 2 w 0).on exch = outerLetter 0 w 2 ∧
      (outerLetter 2 w 1).on exch = outerLetter 0 w 0 ∧
        (outerLetter 2 w 2).on exch = outerLetter 0 w 1 ∧
          (wordLetter 2 w 3).on exch = wordLetter 0 w 3 ∧
            (wordLetter 2 w 4).on exch = wordLetter 0 w 4 := by decide
  have two (x y : FormalTrace.Letter Mom) (h : Letters (outerLetter 2 w 0) (outerLetter 2 w 1)
      (outerLetter 2 w 2) x y) :
      ((massOne (line 2 0) (line 2 3) (line 2 4) (outerLetter 2 w 0) (outerLetter 2 w 1)
        (outerLetter 2 w 2) x y).map (massWordVal 2 w d M)).sum =
      ((massOne (line 0 4) (line 0 0) (line 0 3) (outerLetter 0 w 2) (outerLetter 0 w 0)
        (outerLetter 0 w 1) (x.on exch) (y.on exch)).map (massWordVal 0 w d M)).sum := by
    have h1 : (massOne (line 2 0) (line 2 3) (line 2 4) (outerLetter 2 w 0) (outerLetter 2 w 1)
        (outerLetter 2 w 2) x y).map (List.map (Factor.on exch)) =
        massOne (exch (line 2 0)) (exch (line 2 3)) (exch (line 2 4))
          ((outerLetter 2 w 0).on exch) ((outerLetter 2 w 1).on exch)
            ((outerLetter 2 w 2).on exch) (x.on exch) (y.on exch) := rfl
    have h2 : ∀ t ∈ massOne (line 2 0) (line 2 3) (line 2 4) (outerLetter 2 w 0)
        (outerLetter 2 w 1) (outerLetter 2 w 2) x y, ∀ v, .prop v ∈ t →
          v = line 2 0 ∨ v = line 2 3 ∨ v = line 2 4 := by
      have h3 : ∀ t ∈ massOne (line 2 0) (line 2 3) (line 2 4) (outerLetter 2 w 0)
          (outerLetter 2 w 1) (outerLetter 2 w 2) x y,
            Fits (line 2 0) (line 2 3) (line 2 4) t := by
        simp only [massOne, List.forall_mem_cons]
        exact ⟨by fits h, by fits h, by fits h, by fits h, by fits h,
          by fits h, by fits h, by fits h, by fits h, by fits h,
          by simp⟩
      exact fun t ht => (h3 t ht).prop
    rw [(o2 w).1, (o2 w).2.1, (o2 w).2.2.1, l2.1, l2.2.1, l2.2.2] at h1
    rw [← h1, List.map_map]
    exact congrArg _ (List.map_congr_left fun t ht => massWordVal_exchange hM hd hd0 w (h2 t ht))
  have h := letters_word 2 w
  rw [two _ _ h, two _ _ h.swap, one, l1.1, l1.2.1, l1.2.2, (o1 w).1, (o1 w).2.1, (o1 w).2.2.1,
    (o1 w).2.2.2.1, (o1 w).2.2.2.2, (o2 w).2.2.2.1, (o2 w).2.2.2.2]

/-! ### The mass counterterm -/

omit hM hd hd0 in
/-- The thirty loops have the lines and the letters of the loop. -/
theorem loops_fits (w : Fin 27) {x y : FormalTrace.Letter Mom} (h : Letters (outerLetter 0 w 0)
    (outerLetter 0 w 1) (outerLetter 0 w 2) x y) :
    ∀ t ∈ loops w x y, Fits (line 0 0) (line 0 3) (line 0 4) t := by
  simp only [loops, massAll, List.forall_mem_cons]
  exact ⟨by fits h, by fits h, by fits h, by fits h, by fits h, by fits h,
    by fits h, by fits h, by fits h, by fits h, by fits h, by fits h,
    by fits h, by fits h, by fits h, by fits h, by fits h, by fits h,
    by fits h, by fits h, by fits h, by fits h, by fits h, by fits h,
    by fits h, by fits h, by fits h, by fits h, by fits h, by fits h,
    by simp⟩

/-- One loop: the mass term and the counterterm. -/
theorem loop_tad (hd4 : 4 < d) {t : List (Factor Mom)}
    (ht : Fits (line 0 0) (line 0 3) (line 0 4) t) :
    massWordVal 0 w d M t + ((d - 1) / (d - 3) * M : ℝ) * wordValue 0 w d M (powersMass t) t =
      massCoef d M * wordValueX 0 w d M (powersMassX t) t := by
  have hp : ∀ v, .prop v ∈ t → ∃ i, v = momMass i := fun v hv => by
    rcases ht.prop v hv with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hx : front 0 w M * wordQ d M t ∈ Free vecU (massU M) 2 :=
    mul_mem (front_free 0 w M (.inl rfl)) (Frac.wordQ_free
      ⟨fun v hv => (ht.site v hv).1, fun v hv => loop_off 0 (ht.prop v hv)⟩
        fun v hv => loop_free M 0 (ht.prop v hv))
  have hx' : front 0 w M * wordQ d M t ∈ reg vecU (massU M) (Set.range rowT) := by
    refine mul_mem (front_reg hM w (fun i hi => ?_) 0) (Frac.wordQ_reg fun v hv => ?_)
    · have h : ∀ i ∈ ([0, 1, 2, 4, 5] : List (Fin 13)), ∃ k, rowT k = i := by decide
      exact h i hi
    · rcases ht.prop v hv with rfl | rfl | rfl <;> rw [lineV_loop] <;>
        refine Frac.line_inv_mem (shell_lines hM).on ?_
      exacts [⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
  have h1 := tad_sum hM hd hx hd4
  rw [← tad_shift hM hd hx hd0 hx'] at h1
  rw [wordValue_mass hM hd hd0 w hp, wordValueX_mass hM hd hd0 w hp, massWordVal]
  simp only [mul_right_comm (front 0 w M) _ (wordQ d M t)]
  exact h1

end Arrangement

/-! ### The combinations -/

/-- L4. The subtraction does not change the combination of values. -/
theorem subAt_eq_bareAt {M : ℝ} (hM : 0 < M) {d : ℝ} (hd : d ∈ Dims) : subAt d M = bareAt d M := by
  obtain ⟨hd4, -, hirr⟩ := hd
  have hi : Irr d := fun q h => hirr ⟨q, by exact_mod_cast h.symm⟩
  have hd0 : 0 < d := by linarith
  have h1 (w : Fin 27) := arrangements hM hi hd0 w (by linarith : d ≠ 1)
  have h2 (w : Fin 27) (x y : FormalTrace.Letter Mom) (h : Letters (outerLetter 0 w 0)
      (outerLetter 0 w 1) (outerLetter 0 w 2) x y) :
      ((loops w x y).map (massWordVal 0 w d M)).sum + ((d - 1) / (d - 3) * M : ℝ) *
        ((loops w x y).map fun t => wordValue 0 w d M (powersMass t) t).sum =
      massCoef d M * ((loops w x y).map fun t => wordValueX 0 w d M (powersMassX t) t).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add]
    exact congrArg _ (List.map_congr_left fun t ht =>
      loop_tad hM hi hd0 w hd4 (loops_fits w h t ht))
  have h3 (w : Fin 27) := massWord_sum w fun t => wordValue 0 w d M (powersMass t) t
  have h4 (w : Fin 27) := massWord_sum w fun t => wordValueX 0 w d M (powersMassX t) t
  rw [subAt, bareAt]
  congr 1
  simp only [h3, h4]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e1 := h1 w
  rw [Finset.sum_sub_distrib] at e1
  have e2 := h2 w _ _ (letters_word 0 w)
  have e3 := h2 w _ _ (letters_word 0 w).swap
  linear_combination e3 - e2 - e1

end QED.FourLoop.LoopB.Link

end
