/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.TraceSteps
public import QED.FourLoop.SetFour.TraceSumDegree

/-!
# The lists of steps for the traces of group IV(b)

The inner photon goes around one outer photon (`vert = true`) or around none. For each of the two
cases there is one list of steps, `placeSteps`, which starts with the lines and photons after the
inner photon.

* `bareWord_eq`: the closed loop at a place is the loop without insertions, `before`, `within`,
  `behind`, with the two insertions put in;
* `sum_placeSteps`: the list of steps gives the sum over all places with this `vert` of the traces,
  with the signs and the factors of the lines. The steps leave out the factors of the five
  lines and one more factor of the first line.
* `sum_plainSteps`: the same for the loop without inner photon.
-/

@[expose] public section

open Finset QED.DimReg.FormalTrace QED.FourLoop.LoopB.Link QED.FourLoop.TraceModel

namespace QED.FourLoop.TraceBlade

section Words

variable (E : Fin 3) (w : Fin 27)

/-- The part of the loop before the inner photon. -/
def before : List (Factor Mom) := [.prop (line E 0)]

/-- The part inside the inner photon. -/
def within : Bool → List (Factor Mom)
  | true => [.prop (line E 1), .site (outerLetter E w 0), .prop (line E 2)]
  | false => [.prop (line E 1)]

/-- The part after the inner photon. -/
def behind : Bool → List (Factor Mom)
  | true => [.prop (line E 3), .site (outerLetter E w 1), .prop (line E 4),
      .site (outerLetter E w 2)]
  | false => [.prop (line E 0), .site (outerLetter E w 0), .prop (line E 3),
      .site (outerLetter E w 1), .prop (line E 4), .site (outerLetter E w 2)]

/-- The line that is passed once less than in the other case, or not at all. -/
def spare : Bool → Fin 5
  | true => 0
  | false => 2

/-- **The list of steps** for the places with a given `vert`. -/
def placeSteps (b : Bool) : List (Step Mom) :=
  loopSteps (before E) (within E w b) (behind E w b) ++ [.square (line E (spare b))]

theorem at_decide (f : Fin 5) : decide ((0 : Fin 5) = f) = at' f 0 ∧
    decide ((1 : Fin 5) = f) = at' f 1 ∧ decide ((2 : Fin 5) = f) = at' f 2 ∧
      decide ((3 : Fin 5) = f) = at' f 3 ∧ decide ((4 : Fin 5) = f) = at' f 4 := by
  revert f; decide

/-- **The closed loop at a place** is the loop with the two insertions put in. -/
theorem bareWord_eq (p : Place) : bareWord E w p =
    put (p.pair E w).1 (p.pair E w).2 (at' p.fst) (at' p.snd)
      (loop 3 (before E) (within E w p.vert) (behind E w p.vert)) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := at_decide p.fst
  obtain ⟨b0, b1, b2, b3, b4⟩ := at_decide p.snd
  rcases hv : p.vert with _ | _
  · simp only [bareWord, Place.around, Place.inside, Place.after, Place.seg, hv,
      Bool.false_eq_true, ite_false, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, loop, before, within,
      behind, List.cons_append, List.nil_append, put, LoopB.Link.segment, seg, List.append_assoc]
  · simp only [bareWord, Place.around, Place.inside, Place.after, Place.seg, hv,
      ite_true, a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, loop, before, within,
      behind, List.cons_append, List.nil_append, put, LoopB.Link.segment, seg, List.append_assoc]

/-- The names of the indices of the letters. -/
def nameSet : Finset ℕ := (range 3).filter fun q =>
  countF q [.site (wordLetter 0 w 0), .site (wordLetter 0 w 1), .site (wordLetter 0 w 2),
    .site (wordLetter 0 w 3), .site (wordLetter 0 w 4)] ≠ 0

theorem three_notMem : 3 ∉ nameSet w := by simp [nameSet]

theorem countF_large {z : Letter Mom} {q : ℕ} (hq : 3 ≤ q)
    (hz : (match z with | .idx r => decide (r < 3) | .vec _ => true) = true) :
    countF q [Factor.site z] = 0 := by
  rcases z with v | r
  · rfl
  · have : r < 3 := by simpa using hz
    have h : r ≠ q := by omega
    simp [countF, h]

/-- Every index of the letters occurs twice. -/
theorem countF_letters (q : ℕ) :
    countF q [.site (wordLetter E w 0)] + countF q [.site (wordLetter E w 1)] +
      countF q [.site (wordLetter E w 2)] + countF q [.site (wordLetter E w 3)] +
        countF q [.site (wordLetter E w 4)] = if q ∈ nameSet w then 2 else 0 := by
  by_cases hq : q < 3
  · have : ∀ q < 3, ∀ E w, countF q [.site (wordLetter E w 0)] +
      countF q [.site (wordLetter E w 1)] + countF q [.site (wordLetter E w 2)] +
        countF q [.site (wordLetter E w 3)] + countF q [.site (wordLetter E w 4)] =
          if q ∈ nameSet w then 2 else 0 := by decide +kernel
    exact this q hq E w
  · have h4 : ∀ (E : Fin 3) (w : Fin 27), ∀ i < 5, (match wordLetter E w i with
      | .idx r => decide (r < 3) | .vec _ => true) = true := by decide +kernel
    have h5 (i : ℕ) (hi : i < 5) := countF_large (not_lt.1 hq) (h4 E w i hi)
    have h6 : q ∉ nameSet w := by simp [nameSet, hq]
    rw [h5 0 (by omega), h5 1 (by omega), h5 2 (by omega), h5 3 (by omega), h5 4 (by omega),
      ite_eq_right h6]

theorem countF_outer (q : ℕ) : countF q [.site (outerLetter E w 0)] +
    countF q [.site (outerLetter E w 1)] + countF q [.site (outerLetter E w 2)] =
      countF q [.site (wordLetter E w 0)] + countF q [.site (wordLetter E w 1)] +
        countF q [.site (wordLetter E w 2)] := by
  fin_cases E <;> simp [outerLetter] <;> ring

theorem countF_nil (q : ℕ) : countF q ([] : List (Factor Mom)) = 0 := rfl

theorem countF_loopWord (b : Bool) (q : ℕ) :
    countF q (.site (wordLetter E w 3) :: .site (wordLetter E w 4) ::
      (before E ++ within E w b ++ behind E w b)) = if q ∈ nameSet w then 2 else 0 := by
  rw [← countF_letters E w q, ← countF_outer E w q, countF_site,
    countF_site q (wordLetter E w 4), countF_append, countF_append]
  rcases b with _ | _
  · simp only [before, within, behind, countF_prop, countF_nil]
    rw [countF_site q (outerLetter E w 0), countF_prop,
      countF_site q (outerLetter E w 1), countF_prop]
    ring
  · simp only [before, within, behind, countF_prop, countF_nil]
    rw [countF_site q (outerLetter E w 0), countF_prop, countF_nil,
      countF_site q (outerLetter E w 1), countF_prop]
    ring

end Words

/-! ### The sum over the places -/

/-- The places with a given `vert` as pairs of lines with an order. -/
theorem sum_vert {B : Type*} [AddCommMonoid B] (b : Bool) (F : ℕ → ℕ → Bool → B) :
    ∑ p ∈ places with p.vert = b, F p.fst p.snd p.swap =
      sumLe 5 fun j k => F j k false + F j k true := by
  have h : ∀ b, (places.filter fun p => p.vert = b).val.map
      (fun p : Place => ((p.fst : ℕ), (p.snd : ℕ), p.swap)) =
      (((List.range 5).flatMap fun k => (List.range (k + 1)).flatMap fun j =>
        [(j, k, false), (j, k, true)] : List (ℕ × ℕ × Bool)) : Multiset (ℕ × ℕ × Bool)) := by
    decide +kernel
  have h1 := congrArg (fun s => (s.map fun t : ℕ × ℕ × Bool => F t.1 t.2.1 t.2.2).sum) (h b)
  simp only [Multiset.map_map, Function.comp_def] at h1
  refine Eq.trans h1 ?_
  simp only [Multiset.map_coe, Multiset.sum_coe, sumLe, sum_range_succ, range_zero, sum_empty,
    List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, zero_add, add_zero, List.cons_append]
  abel

/-- The factors of the lines at a place. -/
theorem power_place {C : Type*} [CommRing C] (E : Fin 3) (w : Fin 27) {p : Place}
    (hp : p ∈ places) (x : ℕ → C) (X : Mom → C) (hx : ∀ i : Fin 5, x (i + 1) = X (line E i)) :
    power E x (bareWord E w p) = X (line E (spare p.vert)) ^ 3 *
      weight X (at' p.fst) (at' p.snd)
        (loop 3 (before E) (within E w p.vert) (behind E w p.vert)) := by
  let a (p : Place) (i : ℕ) : ℕ :=
    2 - (if at' p.fst i then 1 else 0) - if at' p.snd i then 1 else 0
  have key : ∀ E, ∀ p ∈ places, ∀ i : Fin 5, expo E p i =
      if p.vert then (if i = 0 then 3 else 0) + a p i else
        ![a p 0 + a p 2, a p 1, 3, a p 3, a p 4] i := by
    decide +kernel
  have hk := key E p hp
  rw [power_eq, Fin.prod_univ_five, hx, hx, hx, hx, hx, hk, hk, hk, hk, hk]
  rcases p.vert with _ | _
  · simp only [Bool.false_eq_true, ite_false, Matrix.cons_val, loop, before, within, behind, spare,
      List.cons_append, List.nil_append, weight, zero_add, Nat.reduceAdd, a]
    ring
  · simp only [ite_true, Fin.isValue, loop, before, within, behind, spare,
      List.cons_append, List.nil_append, weight, zero_add, Nat.reduceAdd, a, Fin.reduceEq,
      ite_false]
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod]
    ring

/-! ### The loop without inner photon -/

/-- The loop without inner photon and without insertions. -/
def plain (w : Fin 27) : List (Factor Mom) :=
  [.prop (line 0 0), .site (outerLetter 0 w 0), .prop (line 0 3), .site (outerLetter 0 w 1),
    .prop (line 0 4), .site (outerLetter 0 w 2)]

theorem loopWord_eq (w : Fin 27) (p : MassPlace) : loopWord w p =
    put (if p.swap then wordLetter 0 w 4 else wordLetter 0 w 3)
      (if p.swap then wordLetter 0 w 3 else wordLetter 0 w 4) (at' p.fst) (at' p.snd)
        (plain w) := by
  have h : ∀ f : Fin 3, decide ((0 : Fin 3) = f) = at' f 0 ∧ decide ((1 : Fin 3) = f) = at' f 1 ∧
      decide ((2 : Fin 3) = f) = at' f 2 := by decide
  obtain ⟨a0, a1, a2⟩ := h p.fst
  obtain ⟨b0, b1, b2⟩ := h p.snd
  simp only [loopWord, a0, a1, a2, b0, b1, b2, plain, put, LoopB.Link.segment, seg,
    List.append_assoc, List.cons_append]

theorem countF_plain (w : Fin 27) (q : ℕ) :
    countF q (.site (wordLetter 0 w 3) :: .site (wordLetter 0 w 4) :: plain w) =
      if q ∈ nameSet w then 2 else 0 := by
  rw [← countF_letters 0 w q, ← countF_outer 0 w q, countF_site,
    countF_site q (wordLetter 0 w 4), plain, countF_prop, countF_site q (outerLetter 0 w 0),
    countF_prop, countF_site q (outerLetter 0 w 1), countF_prop]
  ring

/-- The places in the loop without inner photon as pairs of lines with an order. -/
theorem sum_one_places {B : Type*} [AddCommMonoid B] (F : ℕ → ℕ → Bool → B) :
    ∑ p ∈ onePlaces, F p.fst p.snd p.swap = sumLe 3 fun j k => F j k false + F j k true := by
  have h : onePlaces.val.map (fun p : MassPlace => ((p.fst : ℕ), (p.snd : ℕ), p.swap)) =
      (((List.range 3).flatMap fun k => (List.range (k + 1)).flatMap fun j =>
        [(j, k, false), (j, k, true)] : List (ℕ × ℕ × Bool)) : Multiset (ℕ × ℕ × Bool)) := by
    decide +kernel
  have h1 := congrArg (fun s => (s.map fun t : ℕ × ℕ × Bool => F t.1 t.2.1 t.2.2).sum) h
  simp only [Multiset.map_map, Function.comp_def] at h1
  refine Eq.trans h1 ?_
  simp only [Multiset.map_coe, Multiset.sum_coe, sumLe, sum_range_succ, range_zero, sum_empty,
    List.range_succ, List.range_zero, List.nil_append, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, zero_add, add_zero, List.cons_append]
  abel

theorem powerOne_place {C : Type*} [CommRing C] (w : Fin 27) {p : MassPlace}
    (hp : p ∈ onePlaces) (x : ℕ → C) (X : Mom → C) (hx : ∀ i : Fin 5, x (i + 1) = X (line 0 i)) :
    powerOne x (loopWord w p) = weight X (at' p.fst) (at' p.snd) (plain w) := by
  let a (p : MassPlace) (i : ℕ) : ℕ :=
    2 - (if at' p.fst i then 1 else 0) - if at' p.snd i then 1 else 0
  have hc (i : Fin 5) : propCount (fun v => decide (v = line 0 i)) (loopWord w p) =
      propCount (fun v => decide (v = line 0 i)) (loopWord 0 p) := by
    rw [loopWord_eq, loopWord_eq]
    rcases p with ⟨f, s, c, t⟩
    fin_cases f <;> fin_cases s <;> rfl
  have key : ∀ p ∈ onePlaces,
      3 - propCount (fun v => decide (v = line 0 0)) (loopWord 0 p) = a p 0 ∧
      3 - propCount (fun v => decide (v = line 0 3)) (loopWord 0 p) = a p 1 ∧
      3 - propCount (fun v => decide (v = line 0 4)) (loopWord 0 p) = a p 2 := by
    decide +kernel
  obtain ⟨k0, k3, k4⟩ := key p hp
  rw [powerOne, prod_insert (by decide), prod_insert (by decide), prod_singleton,
    hx, hx, hx, hc, hc, hc, k0, k3, k4]
  simp only [plain, weight, zero_add, Nat.reduceAdd, a]
  ring

section Sum

variable {A : Type*} [Ring A] [Algebra ℂ A] {D : ℕ} (g : Gammas ℂ A D) (M : ℂ)
  (v : Mom → Fin D → ℂ)

theorem both_square (i : ℕ → Fin D) (x y : Letter Mom) (l : List (Step Mom)) (q : Mom)
    (s : Four A) : (exec g M v i x y (l ++ [.square q]) s).both =
      norm M v q ^ 2 • (exec g M v i x y l s).both := by
  rw [exec_append]
  rfl

variable {τ : A →ₗ[ℂ] ℂ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) (h1 : τ 1 = 4)
  (hD : Even D)

include hτ h1 hD

/-- **The list of steps gives the sum over the places** with a given `vert`. -/
theorem sum_placeSteps (E : Fin 3) (w : Fin 27) (b : Bool) (i₀ : Fin D) (x : ℕ → ℂ)
    (hx : ∀ i : Fin 5, x (i + 1) = norm M v (line E i)) :
    x 1 * (∏ i : Fin 5, x (i + 1)) * ∑ i : nameSet w → Fin D,
      τ (exec g M v (names (nameSet w) i₀ i) (wordLetter E w 3) (wordLetter E w 4)
        (placeSteps E w b) 1).both =
      ∑ p ∈ places with p.vert = b, (p.sign : ℂ) * power E x (bareWord E w p) *
        wordTrace (D : ℂ) (pair v) M (bareWord E w p) := by
  have h := sum_exec g M v hτ h1 hD (wordLetter E w 3) (wordLetter E w 4) i₀ (three_notMem w)
    (countF_loopWord E w b)
  have h2 : ∑ p ∈ places with p.vert = b, (p.sign : ℂ) * power E x (bareWord E w p) *
        wordTrace (D : ℂ) (pair v) M (bareWord E w p) = norm M v (line E (spare b)) ^ 3 *
      sumLe 5 (placed M v (wordLetter E w 3) (wordLetter E w 4)
        (loop 3 (before E) (within E w b) (behind E w b))) := by
    let l := loop 3 (before E) (within E w b) (behind E w b)
    let F (j k : ℕ) (s : Bool) : ℂ := norm M v (line E (spare b)) ^ 3 *
      (weight (norm M v) (at' j) (at' k) l * ((if s then -1 else 1) * wordTrace (D : ℂ) (pair v) M
        (put (if s then wordLetter E w 4 else wordLetter E w 3)
          (if s then wordLetter E w 3 else wordLetter E w 4) (at' j) (at' k) l)))
    have h3 := sum_vert b F
    refine Eq.trans (sum_congr rfl fun p hp => ?_) (h3.trans ?_)
    · obtain ⟨hp', rfl⟩ := mem_filter.1 hp
      rw [power_place E w hp' x (norm M v) hx, bareWord_eq E w p, Place.sign, Place.pair]
      simp only [F, l]
      rcases p.swap with _ | _
      · simp only [Bool.false_eq_true, ite_false]
        push_cast
        ring
      · simp only [ite_true]
        push_cast
        ring
    · simp only [sumLe, mul_sum, F, l, placed, ite_true, Bool.false_eq_true, ite_false]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      ring
  have h4 : lines (loop 3 (before E) (within E w b) (behind E w b)) = 5 := by
    rcases b <;> rfl
  rw [h4] at h
  rw [h2, ← h, Fin.prod_univ_five]
  simp only [placeSteps, both_square, map_smul, smul_eq_mul, ← mul_sum]
  have e0 : x 1 = _ := hx 0
  rw [hx 0, hx 1, hx 2, hx 3, hx 4, e0]
  rcases b with _ | _ <;> simp only [loop, before, within, behind, total, spare, List.cons_append,
    List.nil_append] <;> ring

/-- **The loop without inner photon**: its factors in the order of reading, with all insertions,
give the sum over the places. The steps leave out the factors of the three lines. -/
theorem sum_plainSteps (w : Fin 27) (i₀ : Fin D) (x : ℕ → ℂ)
    (hx : ∀ i : Fin 5, x (i + 1) = norm M v (line 0 i)) :
    x 1 * x 4 * x 5 * ∑ i : nameSet w → Fin D,
      τ (exec g M v (names (nameSet w) i₀ i) (wordLetter 0 w 3) (wordLetter 0 w 4)
        ((plain w).map withAll) 1).both =
      ∑ p ∈ onePlaces, (p.sign : ℂ) * powerOne x (loopWord w p) *
        wordTrace (D : ℂ) (pair v) M (loopWord w p) := by
  have h := sum_exec_open g M v hτ h1 hD (wordLetter 0 w 3) (wordLetter 0 w 4) i₀
    (countF_plain w)
  rw [show lines (plain w) = 3 from rfl] at h
  let F (j k : ℕ) (s : Bool) : ℂ := weight (norm M v) (at' j) (at' k) (plain w) *
    ((if s then -1 else 1) * wordTrace (D : ℂ) (pair v) M
      (put (if s then wordLetter 0 w 4 else wordLetter 0 w 3)
        (if s then wordLetter 0 w 3 else wordLetter 0 w 4) (at' j) (at' k) (plain w)))
  have h2 : ∑ p ∈ onePlaces, (p.sign : ℂ) * powerOne x (loopWord w p) *
      wordTrace (D : ℂ) (pair v) M (loopWord w p) =
        sumLe 3 (placed M v (wordLetter 0 w 3) (wordLetter 0 w 4) (plain w)) := by
    refine Eq.trans (sum_congr rfl fun p hp => ?_) ((sum_one_places F).trans ?_)
    · rw [powerOne_place w hp x (norm M v) hx, loopWord_eq, MassPlace.sign]
      simp only [F]
      rcases p.swap with _ | _
      · simp only [Bool.false_eq_true, ite_false]
        push_cast
        ring
      · simp only [ite_true]
        push_cast
        ring
    · simp only [sumLe, F, placed, ite_true, Bool.false_eq_true, ite_false]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      ring
  rw [h2, ← h]
  have e0 : x 1 = _ := hx 0
  have e3 : x 4 = _ := hx 3
  have e4 : x 5 = _ := hx 4
  rw [e0, e3, e4]
  simp only [plain, total]
  ring

end Sum

end QED.FourLoop.TraceBlade

end
