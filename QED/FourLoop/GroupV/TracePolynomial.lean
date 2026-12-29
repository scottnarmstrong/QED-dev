/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordProducts
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The numerator of a word as a polynomial

The trace of a word is a polynomial in the dimension and in the mean momenta of the lines, of degree
at most one in each mean momentum. With Wick's rule the numerator is a finite sum of products of
pairings, in which no line occurs twice (`exists_traceMoment_eq_sum`).
-/

@[expose] public section

open QED QED.WickModel QED.FourLoop QED.DimReg
open QED.DimReg.DilVal
open QED.DimReg.FormalTrace
open QED.FourLoop.ProperTime (dimBand pairings)
open MvPolynomial
open scoped Classical

namespace QED.FourLoop.GroupV.Word

noncomputable section

/-- **One term of Wick's rule for a word**: `σ` pairs lines, and the lines in `S` are not paired and
take the mean of their momentum. -/
def pairingMonomial (v : List (Point 4)) (σ : Equiv.Perm (Fin (lineCount v))) (S :
    Finset (Fin (lineCount v))) (t : Times)
    (s : Fin (lineCount v) → ℝ) : ℝ :=
  (∏ e, if e < σ e then gramInv v t s (lineVector v e) (lineVector v (σ e)) else 1) *
    ∏ e ∈ S, gramInv v t s (lineVector v e) (source v s)

section Degree

variable {V ι R : Type*} [CommRing R]

/-- Index letters carry no vector weight. -/
private def letterWeight (r : V → ℕ) : Letter V → ℕ
  | .vec x => r x
  | .idx _ => 0

/-- The weight of the vectors in a factor. -/
private def factorWeight (r : V → ℕ) : Factor V → ℕ
  | .site z => letterWeight r z
  | .prop x => r x

/-- The weight of all vectors in a list of letters. -/
private abbrev lettersWeight (r : V → ℕ) (l : List (Letter V)) : ℕ :=
  (l.map (letterWeight r)).sum

/-- The weight of all vectors in a list of factors. -/
private abbrev factorsWeight (r : V → ℕ) (w : List (Factor V)) : ℕ :=
  (w.map (factorWeight r)).sum

@[simp] private theorem lettersWeight_cons (r : V → ℕ) (a : Letter V) (l : List (Letter V)) :
    lettersWeight r (a :: l) = letterWeight r a + lettersWeight r l := rfl

/-- Substituting a vector for an index adds its weight at every occurrence. -/
private theorem weight_put_vector (r : V → ℕ) (q : ℕ) (x : V) (l : List (Letter V)) :
    lettersWeight r (l.map (Letter.put q (.vec x))) =
      lettersWeight r l + FormalTrace.count q l * r x := by
  induction l with
  | nil => simp [lettersWeight]
  | cons a l ih =>
    cases a with
    | vec y => simp only [List.map_cons, Letter.put, lettersWeight_cons, letterWeight, ih,
        count_vec, Nat.add_assoc]
    | idx p =>
      by_cases h : p = q <;>
        simp only [List.map_cons, Letter.put, lettersWeight_cons, letterWeight, ih, count_idx,
          h, ite_true, ite_false, Nat.add_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add]
      omega

/-- Renaming an index preserves the vector weight. -/
private theorem weight_put_index (r : V → ℕ) (q p : ℕ) (l : List (Letter V)) :
    lettersWeight r (l.map (Letter.put q (.idx p))) = lettersWeight r l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | vec x => simp only [List.map_cons, Letter.put, lettersWeight_cons, ih]
    | idx s =>
      by_cases h : s = q <;>
        simp only [List.map_cons, Letter.put, lettersWeight_cons, letterWeight, h, ite_true,
          ite_false, ih]

/-- Removing a pair and joining its indices preserves the bound of two occurrences. -/
private theorem count_joined_le_two {a b : Letter V} {l : List (Letter V)}
    (h : ∀ q, FormalTrace.count q (a :: b :: l) ≤ 2) (k : ℕ) :
    FormalTrace.count k (joined a b l) ≤ 2 := by
  have hk := h k
  cases a with
  | vec x =>
    cases b with
    | vec y => simpa [joined] using hk
    | idx p =>
      simp only [joined, count_put_vec]
      split <;> simp only [count_vec, count_idx] at hk <;> omega
  | idx q =>
    cases b with
    | vec y =>
      simp only [joined, count_put_vec]
      split <;> simp only [count_vec, count_idx] at hk <;> omega
    | idx p =>
      have hq := h q
      simp only [count_idx, ite_true] at hk hq
      rw [joined, count_put_idx]
      by_cases hqk : q = k <;> by_cases hpk : p = k <;>
        simp [hqk, hpk] at hk ⊢ <;> omega

/-- A vector paired with an index is substituted into at most one remaining position. -/
private theorem weight_put_le (r : V → ℕ) (q : ℕ) (x : V) (l : List (Letter V))
    (h : FormalTrace.count q l ≤ 1) :
    lettersWeight r (l.map (Letter.put q (.vec x))) ≤ r x + lettersWeight r l := by
  rw [weight_put_vector]
  have hm := Nat.mul_le_mul_right (r x) h
  simp only [Nat.one_mul] at hm
  omega

/-- Degree bounds add under multiplication. -/
private theorem degree_mul_bound (i : ι) {p q : MvPolynomial ι R} {a b : ℕ}
    (hp : p.degreeOf i ≤ a) (hq : q.degreeOf i ≤ b) : (p * q).degreeOf i ≤ a + b :=
  (degreeOf_mul_le i p q).trans (Nat.add_le_add hp hq)

/-- A common degree bound survives subtraction. -/
private theorem degree_sub_bound (i : ι) {p q : MvPolynomial ι R} {k : ℕ}
    (hp : p.degreeOf i ≤ k) (hq : q.degreeOf i ≤ k) : (p - q).degreeOf i ≤ k :=
  (degreeOf_sub_le i p q).trans (max_le hp hq)

/-- A degree bound on every summand bounds the alternating sum over a list. -/
private theorem degree_con_bound {α : Type*} (i : ι) (k : ℕ) (l : List α)
    (f : α → List α → MvPolynomial ι R)
    (h : ∀ z m, (z :: m).Perm l → (f z m).degreeOf i ≤ k) :
    (con f l).degreeOf i ≤ k := by
  induction l generalizing f with
  | nil => simp [con]
  | cons z l ih =>
    rw [con]
    exact degree_sub_bound i (h z l (.refl _)) (ih _ fun y m hm =>
      h y (z :: m) ((List.Perm.swap z y m).trans (hm.cons z)))

/-- Contraction spends at most the vector degree of the two selected letters and the tail. -/
private theorem degree_pair_bound (i : ι) (d : R) (a b : Letter (MvPolynomial ι R))
    (l : List (Letter (MvPolynomial ι R))) (h : ∀ q, FormalTrace.count q (a :: b :: l) ≤ 2)
    (ht : (letterTrace (C d) (fun x y => -(x * y)) (joined a b l)).degreeOf i ≤
      lettersWeight (degreeOf i) (joined a b l)) :
    (pairing (C d) (fun x y => -(x * y)) a b *
        letterTrace (C d) (fun x y => -(x * y)) (joined a b l)).degreeOf i ≤
      lettersWeight (degreeOf i) (a :: b :: l) := by
  cases a with
  | vec x =>
    cases b with
    | vec y =>
      simp only [joined] at ht
      simp only [pairing, joined, lettersWeight_cons, letterWeight]
      rw [← Nat.add_assoc]
      exact degree_mul_bound i (by rw [degreeOf_neg]; exact degreeOf_mul_le i x y) ht
    | idx q =>
      simp only [joined] at ht
      simp only [pairing, one_mul, joined, lettersWeight_cons, letterWeight, zero_add]
      have hq := h q
      simp [count_idx] at hq
      exact ht.trans (weight_put_le _ q x l (by omega))
  | idx q =>
    cases b with
    | vec y =>
      simp only [joined] at ht
      simp only [pairing, one_mul, joined, lettersWeight_cons, letterWeight, zero_add]
      have hq := h q
      simp [count_idx] at hq
      exact ht.trans (weight_put_le _ q y l (by omega))
    | idx p =>
      simp only [joined, weight_put_index] at ht
      simp only [pairing, joined, lettersWeight_cons, letterWeight, zero_add]
      split
      · simpa using degree_mul_bound i (p := C d) (Nat.le_of_eq (degreeOf_C d i)) ht
      · simpa using ht

/-- A letter trace is bounded in degree by the sum of the degrees of its vector letters. -/
private theorem degree_letterTrace_bound (i : ι) (d : R) (l : List (Letter (MvPolynomial ι R))) :
    (∀ q, FormalTrace.count q l ≤ 2) →
    (letterTrace (C d) (fun x y => -(x * y)) l).degreeOf i ≤
      lettersWeight (degreeOf i) l := by
  induction l using word_induction with
  | h0 =>
    intro _
    rw [letterTrace_nil, ← map_ofNat (C : R →+* MvPolynomial ι R) 4]
    simp
  | h a l ih =>
    intro hl
    rw [letterTrace_cons, degreeOf_neg]
    apply degree_con_bound
    intro b m hm
    have hp := hm.cons a
    have hcounts (q : ℕ) : FormalTrace.count q (a :: b :: m) ≤ 2 := by
      rw [count_perm hp]
      exact hl q
    have hlt : (joined a b m).length < l.length := by
      rw [length_joined]
      exact length_lt_of_perm hm
    have hw : lettersWeight (degreeOf i) (a :: b :: m) =
        lettersWeight (degreeOf i) (a :: l) := (hp.map _).sum_eq
    rw [← hw]
    exact degree_pair_bound i d a b m hcounts (ih _ hlt (count_joined_le_two hcounts))

/-- Expanding propagators retains every index and can only lower the vector weight. -/
private theorem degree_ev_bound (i : ι) (r : V → ℕ) (w : List (Factor V))
    (k : ℕ) (f : List (Letter V) → MvPolynomial ι R)
    (h : ∀ l, (∀ q, FormalTrace.count q l = countF q w) → lettersWeight r l ≤ factorsWeight r w →
      (f l).degreeOf i ≤ k) : (ev f 1 w).degreeOf i ≤ k := by
  induction w generalizing f with
  | nil =>
    rw [ev_nil]
    exact h [] (fun _ => rfl) le_rfl
  | cons z w ih =>
    cases z with
    | site a =>
      rw [ev_site]
      apply ih
      intro l hc hw
      apply h (a :: l)
      · intro q
        cases a <;> simp [hc q]
      · exact Nat.add_le_add_left hw (letterWeight r a)
    | prop x =>
      rw [ev_prop]
      apply ih
      intro l hc hw
      simp only [one_mul]
      apply degree_sub_bound
      · exact h l (fun q => by simpa using hc q) (hw.trans (Nat.le_add_left _ _))
      · exact h (.vec x :: l) (fun q => by simpa using hc q) (Nat.add_le_add_left hw (r x))

/-- The degree of a word trace is bounded by the degrees of the vectors of its factors. -/
private theorem degree_wordTrace_bound (i : ι) (d : R) (w : List (Factor (MvPolynomial ι R)))
    (h : ∀ q, countF q w ≤ 2) :
    (wordTrace (C d) (fun x y => -(x * y)) 1 w).degreeOf i ≤
      factorsWeight (degreeOf i) w := by
  rw [wordTrace_eq_ev]
  refine degree_ev_bound i _ w _ _ fun l hc hw => (degree_letterTrace_bound i d l ?_).trans hw
  intro q
  rw [hc q]
  exact h q

end Degree

section PolynomialWord

variable {V W β : Type*}

/-- Apply a function to the vectors stored in a factor. -/
private def mapFactor (f : V → W) : Factor V → Factor W
  | .site z => .site (z.on f)
  | .prop x => .prop (f x)

/-- Mapping the vectors commutes with expanding the propagators. -/
private theorem ev_mapFactor {R : Type*} [CommRing R] (f : V → W)
    (g : List (Letter W) → R) (m : R) (w : List (Factor V)) :
    ev g m (w.map (mapFactor f)) = ev (fun l => g (l.map (Letter.on f))) m w := by
  induction w generalizing g with
  | nil => simp [ev_nil]
  | cons a w ih =>
    cases a with
    | site z => simp only [List.map_cons, mapFactor, ev_site, ih]
    | prop x => simp only [List.map_cons, mapFactor, ev_prop, ih, Letter.on]

/-- Evaluating the scalars of a trace also evaluates the vectors in its factors. -/
private theorem map_scalar_trace {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) (w : List (Factor R)) :
    f (wordTrace d (fun x y => -(x * y)) 1 w) =
      wordTrace (f d) (fun x y => -(x * y)) 1 (w.map (mapFactor f)) := by
  rw [map_wordTrace, map_one, wordTrace_eq_ev, wordTrace_eq_ev, ev_mapFactor]
  exact ev_congr fun l _ => letterTrace_on (f d) f l (fun x y _ _ => by simp)

variable (v : List (Point 4))

/-- Interleave the gap numerators and point factors in trace order. -/
def assemble (atPoint : Point 4 → List (Factor V)) (atGap : Fin (lineCount v) → Factor V) :
    List (Factor V) :=
  (List.ofFn fun k : Fin v.length =>
    (if h : k.val < lineCount v then [atGap ⟨k.val, h⟩] else []) ++
      atPoint (v.get k)).reverse.flatten

/-- Mapping an interleaved word maps each gap and point factor. -/
private theorem map_assemble (f : Factor V → Factor W)
    (atPoint : Point 4 → List (Factor V)) (atGap : Fin (lineCount v) → Factor V) :
    (assemble v atPoint atGap).map f =
      assemble v (fun p => (atPoint p).map f) (fun e => f (atGap e)) := by
  simp only [assemble, List.map_flatten, List.map_reverse, List.map_ofFn]
  apply congrArg (fun g : Fin v.length → List (Factor W) => (List.ofFn g).reverse.flatten)
  funext k
  simp only [Function.comp_apply, List.map_append]
  split <;> simp

/-- The gap positions are the initial segment of the point positions. -/
private theorem sum_over_gaps [AddCommMonoid β] (f : Fin (lineCount v) → β) :
    (∑ k : Fin v.length, if h : k.val < lineCount v then f ⟨k.val, h⟩ else 0) = ∑ e, f e := by
  let j := Fin.castLEEmb (show lineCount v ≤ v.length from Nat.sub_le _ _)
  let g (k : Fin v.length) := if h : k.val < lineCount v then f ⟨k.val, h⟩ else 0
  change ∑ k, g k = _
  calc
    ∑ k, g k = ∑ k ∈ Finset.univ.map j, g k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      apply dite_eq_right
      intro h
      exact hk (Finset.mem_map.mpr ⟨⟨k.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    _ = ∑ e, f e := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun e _ => dite_eq_left e.isLt

/-- A sum over the interleaved word is the sum over gaps plus the sum over points. -/
private theorem sum_assemble [AddCommMonoid β] (f : Factor V → β)
    (atPoint : Point 4 → List (Factor V)) (atGap : Fin (lineCount v) → Factor V) :
    ((assemble v atPoint atGap).map f).sum =
      (∑ e, f (atGap e)) + ((v.flatMap atPoint).map f).sum := by
  have hpoint :
      (∑ k : Fin v.length, ((atPoint (v.get k)).map f).sum) =
        ((v.flatMap atPoint).map f).sum := by
    rw [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
      List.map_map, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  rw [← hpoint, ← sum_over_gaps v (fun e => f (atGap e)), ← Finset.sum_add_distrib]
  simp only [assemble, List.map_flatten, List.sum_flatten, List.map_reverse, List.sum_reverse,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.map_append, List.sum_append]
  congr 1
  split <;> simp

/-- The lines that `σ` does not pair. -/
private abbrev FixedLine {n : ℕ} (σ : Equiv.Perm (Fin n)) := {e : Fin n // σ e = e}

/-- Polynomials with one variable for each line that is not paired; the coefficients are polynomials
in the dimension. -/
private abbrev TracePoly {n : ℕ} (σ : Equiv.Perm (Fin n)) :=
  MvPolynomial (FixedLine σ) (Polynomial ℝ)

/-- A real number as a constant polynomial. -/
private def liftReal {ι : Type*} (x : ℝ) : MvPolynomial ι (Polynomial ℝ) :=
  C (Polynomial.C x)

/-- The name of the common index of a pair of lines. -/
private def pairName {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n) : ℕ :=
  6 + (min e (σ e)).val

/-- Use one polynomial variable for the source pairing of each unpaired line. -/
private def polynomialNumerator {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin n) :
    Factor (TracePoly σ) :=
  if h : σ e = e then .prop (1 - X ⟨e, h⟩) else .site (.idx (pairName σ e))

/-- The word of matrices in which a variable stands for the mean of each line that is not paired. -/
private def polynomialWord (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) : List (Factor (TracePoly σ)) :=
  F.map (mapFactor liftReal) ++
    assemble v (fun p => (pointFactors pr ki p).map (mapFactor liftReal)) (polynomialNumerator σ)

/-- Separate sums over the constant factors and the gap numerators of the polynomial word. -/
private theorem sum_polynomialWord [AddCommMonoid β] (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (f : Factor (TracePoly σ) → β) :
    ((polynomialWord v F pr ki σ).map f).sum =
      (((F ++ v.flatMap (pointFactors pr ki)).map (mapFactor liftReal)).map f).sum +
        ∑ e, f (polynomialNumerator σ e) := by
  have h :
      (v.flatMap fun p => (pointFactors pr ki p).map (mapFactor (liftReal (ι := FixedLine σ)))) =
        (v.flatMap (pointFactors pr ki)).map (mapFactor liftReal) := by
    exact List.map_flatMap.symm
  simp only [polynomialWord, List.map_append, List.sum_append, sum_assemble, h]
  ac_rfl

/-- The number of times the index `q` is in a factor. -/
private def indexWeight (q : ℕ) : Factor V → ℕ
  | .site (.idx p) => if p = q then 1 else 0
  | _ => 0

/-- Counting an index is summing its indicator over the list. -/
private theorem countF_as_sum (q : ℕ) (l : List (Factor V)) :
    countF q l = (l.map (indexWeight q)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | prop x => simp [indexWeight, ← ih]
    | site z =>
      cases z with
      | vec x => simp [indexWeight, ← ih]
      | idx p => simp [indexWeight, ← ih, Nat.add_comm]

/-- Mapping vectors leaves all index names intact. -/
private theorem countF_mapFactor (f : V → W) (q : ℕ) (l : List (Factor V)) :
    countF q (l.map (mapFactor f)) = countF q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | prop x => simp [mapFactor, ih]
    | site z => cases z <;> simp [mapFactor, Letter.on, ih]

/-- A name assigned by a pairing identifies at most the two lines of one orbit. -/
private theorem same_pairName {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
    (e g : Fin n) (h : pairName σ e = pairName σ g) : g = e ∨ g = σ e := by
  have hmin : min e (σ e) = min g (σ g) := by
    apply Fin.ext
    unfold pairName at h
    omega
  rcases min_cases e (σ e) with ⟨he, _⟩ | ⟨he, _⟩ <;>
    rcases min_cases g (σ g) with ⟨hg, _⟩ | ⟨hg, _⟩ <;>
    rw [he, hg] at hmin
  · exact Or.inl hmin.symm
  · exact Or.inr ((congrArg σ hmin).trans (hσ g)).symm
  · exact Or.inr hmin.symm
  · exact Or.inl (σ.injective hmin).symm

/-- Count the index sites contributed by the gap numerators. -/
private theorem gap_index_count {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : ℕ) :
    (∑ e, indexWeight q (polynomialNumerator σ e)) =
      (Finset.univ.filter fun e => σ e ≠ e ∧ pairName σ e = q).card := by
  have h (e : Fin n) : indexWeight q (polynomialNumerator σ e) =
      if σ e ≠ e ∧ pairName σ e = q then 1 else 0 := by
    by_cases he : σ e = e <;> simp [polynomialNumerator, he, indexWeight]
  simp only [h, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Each gap name occurs at most twice, and lies in the reserved range starting at six. -/
private theorem gap_index_bounds {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
    (q : ℕ) : (∑ e, indexWeight q (polynomialNumerator σ e)) ≤ 2 ∧
      (q < 6 → (∑ e, indexWeight q (polynomialNumerator σ e)) = 0) := by
  rw [gap_index_count]
  let s := Finset.univ.filter fun e => σ e ≠ e ∧ pairName σ e = q
  change s.card ≤ 2 ∧ (q < 6 → s.card = 0)
  have hname (e : Fin n) (he : e ∈ s) : pairName σ e = q :=
    ((Finset.mem_filter.mp he).2).2
  constructor
  · rcases s.eq_empty_or_nonempty with hs | ⟨e, he⟩
    · simp [hs]
    · refine (Finset.card_le_card (t := {e, σ e}) ?_).trans Finset.card_le_two
      intro g hg
      simpa using same_pairName σ hσ e g ((hname e he).trans (hname g hg).symm)
  · intro hq
    apply Finset.card_eq_zero.mpr
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
    have hn := hname e he
    unfold pairName at hn
    omega

/-- The hypotheses on point names and on pairings give the trace its index bound. -/
private theorem polynomialWord_count (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (h : HasFreeIndices v F pr ki) (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ)
    (q : ℕ) : countF q (polynomialWord v F pr ki σ) ≤ 2 := by
  rw [countF_as_sum, sum_polynomialWord, ← countF_as_sum, countF_mapFactor]
  have hc := gap_index_bounds σ hσ q
  by_cases hq : 6 ≤ q
  · rw [(h q).2 hq, zero_add]
    exact hc.1
  · rw [hc.2 (by omega), add_zero]
    exact (h q).1

/-- Real constants have no degree in the line variables. -/
private theorem constant_factorsWeight {ι : Type*} (i : ι) (l : List (Factor ℝ)) :
    factorsWeight (degreeOf i) (l.map (mapFactor liftReal)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : factorWeight (degreeOf i) (mapFactor liftReal a) = 0 := by
      rcases a with (x | q) | x <;> simp [mapFactor, factorWeight, letterWeight, Letter.on,
          liftReal]
    change factorWeight (degreeOf i) (mapFactor liftReal a) + factorsWeight (degreeOf i) _ = 0
    rw [ha, zero_add, ih]

/-- Each line variable appears in the numerator of just its own gap. -/
private theorem gap_degree_bound {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : FixedLine σ) :
    (∑ e, factorWeight (degreeOf i) (polynomialNumerator σ e)) ≤ 1 := by
  have h (e : Fin n) :
      factorWeight (degreeOf i) (polynomialNumerator σ e) ≤ if e = i.val then 1 else 0 := by
    by_cases he : σ e = e
    · rw [polynomialNumerator, dite_eq_left he, factorWeight]
      refine (degreeOf_sub_le i 1 (X ⟨e, he⟩)).trans ?_
      have hEq : (i = ⟨e, he⟩) ↔ e = i.val := ⟨fun h => (congrArg Subtype.val h).symm,
        fun h => Subtype.ext h.symm⟩
      simp [degreeOf_X, hEq]
    · simp [polynomialNumerator, he, factorWeight, letterWeight]
  exact (Finset.sum_le_sum fun e _ => h e).trans (by simp)

/-- The dimension is the coefficient variable and the source pairings are monomial variables. -/
private def tracePolynomial (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) : TracePoly σ :=
  wordTrace (C Polynomial.X) (fun x y => -(x * y)) 1 (polynomialWord v F pr ki σ)

/-- The trace polynomial is of degree at most one in every line variable. -/
private theorem tracePolynomial_degree (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (h : HasFreeIndices v F pr ki) (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ)
    (i : FixedLine σ) : (tracePolynomial v F pr ki σ).degreeOf i ≤ 1 := by
  refine (degree_wordTrace_bound i _ _ (polynomialWord_count v F pr ki h σ hσ)).trans ?_
  change ((polynomialWord v F pr ki σ).map (factorWeight (degreeOf i))).sum ≤ 1
  rw [sum_polynomialWord]
  change factorsWeight (degreeOf i) _ + _ ≤ 1
  rw [constant_factorsWeight, zero_add]
  exact gap_degree_bound σ i

/-- The pairing of a line with the linear term of the exponent. -/
private def sourcePair (t : Times) (s : Fin (lineCount v) → ℝ) (e : Fin (lineCount v)) : ℝ :=
  gramInv v t s (lineVector v e) (source v s)

/-- The evaluation at the dimension `d` and at the pairings of the lines with the linear term. -/
private def evaluate (σ : Equiv.Perm (Fin (lineCount v))) (d : ℝ) (t : Times)
    (s : Fin (lineCount v) → ℝ) : TracePoly σ →+* ℝ :=
  eval₂Hom (Polynomial.evalRingHom d) (fun e => sourcePair v t s e.val)

/-- Substituting the source pairings into the polynomial word gives the original word. -/
private theorem evaluate_polynomialWord (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (d : ℝ) (t : Times) (s : Fin (lineCount v) → ℝ) :
    (polynomialWord v F pr ki σ).map (mapFactor (evaluate v σ d t s)) =
      F ++ wordFactors v pr ki t 1 s σ := by
  have hc (l : List (Factor ℝ)) :
      (l.map (mapFactor liftReal)).map (mapFactor (evaluate v σ d t s)) = l := by
    rw [List.map_map]
    calc
      _ = l.map id := by
        refine List.map_congr_left fun a _ => ?_
        rcases a with (x | q) | x <;> simp [mapFactor, Letter.on, evaluate, liftReal]
      _ = l := List.map_id l
  have hn (e : Fin (lineCount v)) :
      mapFactor (evaluate v σ d t s) (polynomialNumerator σ e) = lineNumerator v t 1 s σ e := by
    by_cases he : σ e = e <;>
      simp [polynomialNumerator, lineNumerator, he, mapFactor, Letter.on, lineMean, pairName,
          evaluate, sourcePair]
  simp only [polynomialWord, List.map_append, map_assemble, hc, hn]
  rfl

/-- Evaluation commutes with both the numerator expansion and the trace contractions. -/
private theorem evaluate_tracePolynomial (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (σ : Equiv.Perm (Fin (lineCount v))) (d : ℝ) (t : Times) (s : Fin (lineCount v) → ℝ) :
    (tracePolynomial v F pr ki σ).eval₂ (Polynomial.evalRingHom d) (fun e =>
        sourcePair v t s e.val) =
      wordTrace d (fun x y : ℝ => -(x * y)) 1 (F ++ wordFactors v pr ki t 1 s σ) := by
  change evaluate v σ d t s (tracePolynomial v F pr ki σ) = _
  rw [tracePolynomial, map_scalar_trace, evaluate_polynomialWord]
  simp [evaluate]

end PolynomialWord

section Monomials

variable (v : List (Point 4))

/-- Forget the fixed-line subtype in a monomial's support. -/
private def monomialLines {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : FixedLine σ →₀ ℕ) :
    Finset (Fin n) :=
  m.support.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Every line in the support of a monomial is unpaired. -/
private theorem monomialLines_fixed {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : FixedLine σ →₀ ℕ)
    (e : Fin n) (he : e ∈ monomialLines σ m) : σ e = e := by
  obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
  exact e'.property

/-- Evaluate each square-free monomial as a product over its unpaired lines. -/
private theorem trace_as_monomial_sum (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (h : HasFreeIndices v F pr ki) (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ)
    (d : ℝ) (t : Times) (s : Fin (lineCount v) → ℝ) :
    wordTrace d (fun x y : ℝ => -(x * y)) 1 (F ++ wordFactors v pr ki t 1 s σ) =
      ∑ m ∈ (tracePolynomial v F pr ki σ).support,
        ((tracePolynomial v F pr ki σ).coeff m).eval d *
          ∏ e ∈ monomialLines σ m, sourcePair v t s e := by
  rw [← evaluate_tracePolynomial v F pr ki σ d t s, eval₂_eq]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [monomialLines, Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun e he => ?_
  have hle := (monomial_le_degreeOf e hm).trans (tracePolynomial_degree v F pr ki h σ hσ e)
  have hne := Finsupp.mem_support_iff.mp he
  rw [show m e = 1 by omega, pow_one]
  rfl

/-- Each covariance contributes a constant factor of one half. -/
private def covarianceScale {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ e, if e < σ e then (2 : ℝ)⁻¹ else 1

/-- The product of the pairings of the paired lines, without the factors `1/2`. -/
private def covarianceProduct (σ : Equiv.Perm (Fin (lineCount v))) (t : Times)
    (s : Fin (lineCount v) → ℝ) : ℝ :=
  ∏ e, if e < σ e then gramInv v t s (lineVector v e) (lineVector v (σ e)) else 1

/-- Split off the constant normalizations from the paired covariances. -/
private theorem split_covariances (σ : Equiv.Perm (Fin (lineCount v))) (t : Times)
    (s : Fin (lineCount v) → ℝ) :
    (∏ e, if e < σ e then gramInv v t s (lineVector v e) (lineVector v (σ e)) / 2 else 1) =
      covarianceScale σ * covarianceProduct v σ t s := by
  rw [covarianceScale, covarianceProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e < σ e <;> simp [he, div_eq_mul_inv, mul_comm]

/-- Each trace monomial multiplied by the paired covariances is a `mono` term. -/
private theorem pairing_as_monomial_sum (F : List (Factor ℝ)) (pr ki : Letter ℝ)
    (h : HasFreeIndices v F pr ki) (σ : Equiv.Perm (Fin (lineCount v))) (hσ : Function.Involutive σ)
    (d : ℝ) (t : Times) (s : Fin (lineCount v) → ℝ) :
    (∏ e, if e < σ e then gramInv v t s (lineVector v e) (lineVector v (σ e)) / 2 else 1) *
        wordTrace d (fun x y : ℝ => -(x * y)) 1 (F ++ wordFactors v pr ki t 1 s σ) =
      ∑ m ∈ (tracePolynomial v F pr ki σ).support,
        (covarianceScale σ * ((tracePolynomial v F pr ki σ).coeff m).eval d) *
          pairingMonomial v σ (monomialLines σ m) t s := by
  rw [split_covariances v σ t s, trace_as_monomial_sum v F pr ki h σ hσ d t s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold pairingMonomial covarianceProduct sourcePair
  ac_rfl

/-- Membership in the Wick pairing sum means that the permutation is an involution. -/
private theorem involutive_of_mem_pairings {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : σ ∈ pairings n) : Function.Involutive σ :=
  (Finset.mem_filter.mp h).2

end Monomials

/-- **The numerator of a word is a polynomial in the dimension and in the pairings**: a finite sum
of terms of Wick's rule, with coefficients that are polynomials in the dimension. -/
theorem exists_traceMoment_eq_sum {v : List (Point 4)} {F : List (Factor ℝ)} {pr ki : Letter ℝ}
    (h : HasFreeIndices v F pr ki) :
    ∃ m : ℕ, ∃ a : Fin m → Polynomial ℝ, ∃ σ : Fin m → Equiv.Perm (Fin (lineCount v)),
      ∃ S : Fin m → Finset (Fin (lineCount v)),
      (∀ i, (∀ e, σ i (σ i e) = e) ∧ ∀ e ∈ S i, σ i e = e) ∧
      ∀ d t s, traceMoment v d F pr ki t 1 s =
        ∑ i, (a i).eval d * pairingMonomial v (σ i) (S i) t s := by
  let Term := Σ σ : (pairings (lineCount v)), (tracePolynomial v F pr ki σ.val).support
  let m := Fintype.card Term
  let e : Fin m ≃ Term := (Fintype.equivFin Term).symm
  let a (j : Term) : Polynomial ℝ :=
    Polynomial.C (covarianceScale j.1.val) * (tracePolynomial v F pr ki j.1.val).coeff j.2.val
  let S (j : Term) : Finset (Fin (lineCount v)) := monomialLines j.1.val j.2.val
  refine ⟨m, a ∘ e, fun i => (e i).1.val, S ∘ e, ?_, ?_⟩
  · intro i
    exact ⟨involutive_of_mem_pairings (e i).1.property, monomialLines_fixed _ _⟩
  · intro d t s
    change traceMoment v d F pr ki t 1 s =
      ∑ i : Fin m, (a (e i)).eval d * pairingMonomial v (e i).1.val (S (e i)) t s
    rw [e.sum_comp (fun j => (a j).eval d * pairingMonomial v j.1.val (S j) t s),
      Fintype.sum_sigma]
    simp only [a, Polynomial.eval_mul, Polynomial.eval_C]
    rw [traceMoment, ← Finset.sum_coe_sort (pairings (lineCount v))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let P := tracePolynomial v F pr ki σ.val
    let summand (u : FixedLine σ.val →₀ ℕ) :=
      (covarianceScale σ.val * (P.coeff u).eval d) *
          pairingMonomial v σ.val (monomialLines σ.val u) t s
    change _ = ∑ u : P.support, summand u.val
    rw [Finset.sum_coe_sort P.support summand]
    exact pairing_as_monomial_sum v F pr ki h σ.val (involutive_of_mem_pairings σ.property) d t s

end

end QED.FourLoop.GroupV.Word

end
