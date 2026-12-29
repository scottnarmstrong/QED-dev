/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Like
public import QED.FourLoop.LineTrace.Outer

/-!
# The Pauli projection of an electron line as a list of words

An electron line is given by its points in the order of the arrow: the ends of the photons, the
external vertex, unit points (each of them repeats the line on which it lies), and the point where
the transfer enters. The outgoing end is the first letter of the word.

* `Point`, `lineAt`, `lineWord`: the momenta of the lines, and the word;
* `restSum`, `kickSum`, `massSum`: the readings, with the sum over the directions orthogonal to
  the outer momentum as in the definition of the projection;
* `reading`: the projection with the first order in the transfer and the inverse lines;
* `restTerms`, `kickTerms`, `pauliTerms`, `massTerms`: the same as terms without any vector in the
  place of an index;
* `pauliTerms_sum`, `massTerms_sum`: **the sum of the traces of these terms is the reading**.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.FourLoop.LineTrace

/-- A point of an electron line. -/
inductive Point
  | ph (i : ℕ)
  | probe
  | unit
  | kick
  deriving DecidableEq

/-- The external momentum. -/
def outP : List (ℕ × ℤ) := [(0, 1)]

/-- The momentum of the line behind the point `e`. -/
def lineAt (v : List Point) (e : ℕ) : List (ℕ × ℤ) :=
  (0, 1) :: ((List.range 4).filter fun i => (v.take (e + 1)).count (.ph i) = 1).map
      fun i => (i + 1, 1)

/-- The letters of a point, for given letters of the external vertex and of the transfer. -/
def Point.site (pr ki : Letter (List (ℕ × ℤ))) : Point → List (Factor (List (ℕ × ℤ)))
  | .ph i => [.site (.idx (2 + i))]
  | .probe => [.site pr]
  | .unit => []
  | .kick => [.site ki]

/-- The word of a line, outgoing end first. -/
def lineWord (pr ki : Letter (List (ℕ × ℤ))) (v : List Point) : List (Factor (List (ℕ × ℤ))) :=
  ((List.range v.length).map fun k => (if k + 1 < v.length then [.prop (lineAt v k)] else []) ++
    (v.getD k .unit).site pr ki).reverse.flatten

/-- The letters of a point: the external vertex has the index `0`, the transfer the index `1`. -/
def Point.item : Point → List Item
  | .ph i => [.idx (2 + i)]
  | .probe => [.idx 0]
  | .unit => []
  | .kick => [.idx 1]

/-- The word of a line, outgoing end first. -/
def itemWord (v : List Point) : List Item :=
  ((List.range v.length).map fun k => (if k + 1 < v.length then [.line (lineAt v k)] else []) ++
    (v.getD k .unit).item).reverse.flatten

/-- The photons with both ends on the line. -/
def photons (v : List Point) : List ℕ := (List.range 4).filter fun i => v.count (.ph i) = 2

/-- The numbers of the lines. -/
def lineNos (num : List (ℕ × ℤ) → ℕ) (v : List Point) : List ℕ :=
  (List.range (v.length - 1)).map fun e => num (lineAt v e)

/-- The factors of the word of letters of a line are the word of the line with the index `0` for the
external vertex and the index `1` for the transfer. -/
theorem itemWord_factor (v : List Point) :
    (itemWord v).map Item.factor = lineWord (.idx 0) (.idx 1) v := by
  rw [itemWord, lineWord, List.map_flatten, List.map_reverse, List.map_map]
  congr 3
  funext k
  rw [Function.comp_apply, List.map_append]
  congr 1
  · split_ifs <;> rfl
  · cases v.getD k .unit <;> rfl

/-- Without a point for the transfer its letter does not matter. -/
theorem lineWord_kick {v : List Point} (hv : .kick ∉ v) (pr ki ki' : Letter (List (ℕ × ℤ))) :
    lineWord pr ki v = lineWord pr ki' v := by
  rw [lineWord, lineWord]
  congr 2
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have h : v[k] ≠ .kick := fun e => hv (e ▸ List.getElem_mem hk)
  cases hz : v[k] with
  | kick => exact absurd hz h
  | _ => rfl

/-- The letter `z` in the place of the transfer. -/
def atKick (z : Letter (List (ℕ × ℤ))) (q : ℕ) : Letter (List (ℕ × ℤ)) :=
  if q = 1 then z else .idx q

/-- Putting the letter `z` in the place of the index `1` turns the word with this index for the
transfer into the word with the letter `z`. -/
theorem lineWord_sub (z : Letter (List (ℕ × ℤ))) (v : List Point) :
    (lineWord (.idx 0) (.idx 1) v).map (Factor.sub (atKick z)) = lineWord (.idx 0) z v := by
  rw [lineWord, lineWord, List.map_flatten, List.map_reverse, List.map_map]
  congr 3
  funext k
  rw [Function.comp_apply, List.map_append]
  congr 1
  · split_ifs <;> rfl
  · cases v.getD k .unit with
    | ph i =>
      have h : 2 + i ≠ 1 := by omega
      simp only [Point.site, List.map_cons, List.map_nil, Factor.sub, Letter.sub, atKick,
        ite_eq_right h]
    | _ => rfl

/-- Putting a vector in the place of the index `1` removes this index from a word and keeps the
number of occurrences of all other indices. -/
theorem countF_atKick (x : List (ℕ × ℤ)) (q : ℕ) (w : List (Factor (List (ℕ × ℤ)))) :
    countF q (w.map (Factor.sub (atKick (.vec x)))) = if q = 1 then 0 else countF q w := by
  induction w with
  | nil => simp
  | cons z w ih =>
    rw [List.map_cons]
    rcases z with (v | r) | v
    · simpa [Factor.sub, Letter.sub] using ih
    · by_cases hr : r = 1
      · subst hr
        simp only [Factor.sub, Letter.sub, atKick, ite_true, countF_vec, ih, countF_idx]
        split_ifs <;> omega
      · simp only [Factor.sub, Letter.sub, atKick, ite_eq_right hr, countF_idx, ih]
        split_ifs <;> omega
    · simpa [Factor.sub] using ih

section Sum

variable {C : Type*} [CommRing C] (Δ : Data C)

/-- The trace of a line with the outer factor `F`. -/
def lineTrace (F : List (Factor (List (ℕ × ℤ)))) (pr ki : Letter (List (ℕ × ℤ))) (v : List Point) :
    C := wordTrace Δ.dim Δ.pair 1 (F ++ lineWord pr ki v)

/-- The Pauli projection at transfer zero, times `16 (d - 1) (d - 2)`. The sum over the directions
orthogonal to the outer momentum is the sum over all directions plus the term with this momentum. -/
def restSum (v : List Point) : C :=
  let S (a : Letter (List (ℕ × ℤ))) :=
    lineTrace Δ [.prop outP, .site (.idx 0), .site a, .site a] (.idx 0) a v -
      lineTrace Δ [.prop outP, .site a, .site (.idx 0), .site a] (.idx 0) a v -
      lineTrace Δ [.site a, .site (.idx 0), .site a, .prop outP] (.idx 0) a v +
      lineTrace Δ [.site a, .site a, .site (.idx 0), .prop outP] (.idx 0) a v
  S (.idx 1) + S (.vec outP) + 2 * (Δ.dim - 1) ^ 2 *
    lineTrace Δ [.prop outP, .site (.idx 0), .prop outP] (.idx 0) (.idx 1) v

/-- The part of the first order in the transfer, times `8 (d - 1) (d - 2)`. -/
def kickSum (v : List Point) : C :=
  let S (a : Letter (List (ℕ × ℤ))) :=
    lineTrace Δ [.prop outP, .site a, .site (.idx 0), .prop outP] (.idx 0) a v -
      lineTrace Δ [.prop outP, .site (.idx 0), .site a, .prop outP] (.idx 0) a v
  S (.idx 1) + S (.vec outP)

/-- The trace of a line without external vertex. -/
def massSum (v : List Point) : C := lineTrace Δ [.prop outP] (.idx 0) (.idx 1) v

/-- The sign of a line: each propagator is `-(1 - slash q) / (q ^ 2 + 1)`. -/
def lineSign (v : List Point) : ℤ := (-1) ^ (v.length - 1)

/-- The product of the inverse lines, with the sign of the line. -/
def lineInv (num : List (ℕ × ℤ) → ℕ) (v : List Point) : C :=
  lineSign v * ((lineNos num v).map Δ.inv).prod

/-- **The Pauli projection of a line**: the transfer is `-1/2` before the external vertex and `1/2`
behind it; here all is multiplied with `2`, and one factor `2` belongs to each inverse line if the
variables are half the labels. There is no sign for the photons, see `photonSign`. -/
def reading (num : List (ℕ × ℤ) → ℕ) (v : List Point) : C :=
  2 * lineInv Δ num v * restSum Δ v + ((List.range (v.length - 1)).map fun g =>
    (if .probe ∈ v.take (g + 1) then 1 else -1) * lineInv Δ num (v.insertIdx (g + 1) .kick) *
      kickSum Δ (v.insertIdx (g + 1) .kick)).sum

end Sum

/-- The sign of the summed photon indices. The formal trace contracts the two matrices of an index
to `-d`, the programs contract them to `d`: `Term.trace` has a sign for each index. The coefficients
of the terms have the opposite sign for the photons, so the sum is the reading without a sign. -/
def photonSign (v : List Point) : ℤ := (-1) ^ (photons v).length

/-- The part at transfer zero, times `m`. -/
def restTerms (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) : List Term :=
  let q := 0 :: (photons v).map (2 + ·)
  let m := m * lineSign v * photonSign v
  [⟨[[-8, 4], [m]], lineNos num v, q, .idx 0 :: .line outP :: itemWord v⟩,
    ⟨[[-8, 4], [m]], lineNos num v, q, .line outP :: .idx 0 :: itemWord v⟩,
    ⟨[[0, 8, -4], [m]], lineNos num v, q, .line outP :: .idx 0 :: .line outP :: itemWord v⟩]

/-- The part of the first order in the transfer, times `m`. -/
def kickTerms (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) : List Term :=
  let q := 0 :: 1 :: (photons v).map (2 + ·)
  let m := m * lineSign v * photonSign v
  [⟨[[m]], lineNos num v, q, .line outP :: .idx 1 :: .idx 0 :: .line outP :: itemWord v⟩,
    ⟨[[-m]], lineNos num v, q, .line outP :: .idx 0 :: .idx 1 :: .line outP :: itemWord v⟩]

/-- The square of a sign is `1`. -/
theorem sq_sign {C : Type*} [CommRing C] (n : ℕ) : (-1 : C) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The Pauli projection of a line, times `m`. -/
def pauliTerms (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) : List Term :=
  restTerms num m v ++ (List.range (v.length - 1)).flatMap fun g =>
    kickTerms num (if .probe ∈ v.take (g + 1) then m else -m) (v.insertIdx (g + 1) .kick)

/-- A line without external vertex, times `m`. -/
def massTerms (num : List (ℕ × ℤ) → ℕ) (m : ℤ) (v : List Point) : List Term :=
  [⟨[[m * lineSign v * photonSign v]], lineNos num v, (photons v).map (2 + ·),
    .line outP :: itemWord v⟩]

/-- All terms are closed. -/
def allClosed (l : List Term) : Bool := l.all fun t => closed t.q t.w

/-- The factors of a closed word are paired. -/
theorem pairedF_of_closed {q : List ℕ} {w : List Item} (h : closed q w = true) :
    PairedF (w.map Item.factor) := fun r => by
  have hc := of_decide_eq_true h
  rw [countF_factor]
  by_cases hq : r ∈ q
  · exact .inr (hc.2.1 r hq)
  · exact .inl (List.count_eq_zero_of_not_mem fun e => hq (hc.2.2 r e))

section Sum

variable {C : Type*} [CommRing C] {Δ : Data C} (hs : Δ.Symm) (h1 : Δ.gram 0 0 = 1)
  (num : List (ℕ × ℤ) → ℕ) (m : ℤ)

include h1 in
/-- The scalar product of the external momentum with itself is `-1`. -/
theorem pair_outP : Δ.pair outP outP = -1 := by
  simp [Data.pair, Data.dots, outP, h1]

include hs h1

/-- The sum of the traces of the terms at transfer zero is `m` times twice the inverse lines times
`restSum`. -/
theorem restTerms_sum {v : List Point} (hv : .kick ∉ v)
    (hc : allClosed (restTerms num m v) = true) :
    ((restTerms num m v).map (Term.trace Δ)).sum =
      m * (2 * lineInv Δ num v * restSum Δ v) := by
  have h0 := List.all_eq_true.1 hc
    ⟨[[-8, 4], [m * lineSign v * photonSign v]], lineNos num v, 0 :: (photons v).map (2 + ·),
      .line outP :: .idx 0 :: itemWord v⟩ (by simp [restTerms])
  have hW : PairedF (.site (.idx 0) :: lineWord (.idx 0) (.idx 1) v) := fun q => by
    simpa [Item.factor, itemWord_factor] using pairedF_of_closed h0 q
  have hy : countF 1 (lineWord (.idx 0) (.idx 1) v) = 0 := by
    rw [← itemWord_factor, countF_factor]
    refine List.count_eq_zero_of_not_mem fun e => ?_
    have := (of_decide_eq_true h0).2.2 1 (by
      simp only [indices, List.filterMap_cons] at e ⊢
      exact List.mem_cons_of_mem _ e)
    simp at this
    omega
  have key := outer_rest Δ.dim (pair_comm hs) (pair_outP h1) (by norm_num : (1 : ℕ) ≠ 0) hW hy
  simp only [restSum, lineTrace, lineWord_kick hv (.idx 0) (.vec outP) (.idx 1)]
  simp only at key
  rw [key]
  simp only [restTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.trace,
    Term.coeff, itemWord_factor, Item.factor, List.length_cons, List.length_map, lineInv,
    List.prod_cons, List.prod_nil, polyAt_cons, polyAt_nil, List.cons_append, List.nil_append,
    photonSign]
  push_cast
  refine Eq.trans (b := ((-1 : C) ^ (photons v).length * (-1) ^ (photons v).length) * _) ?_
    (by rw [sq_sign, one_mul])
  ring

/-- The sum of the traces of the terms of the first order is `m` times the inverse lines times
`kickSum`. -/
theorem kickTerms_sum {v : List Point} (hc : allClosed (kickTerms num m v) = true) :
    ((kickTerms num m v).map (Term.trace Δ)).sum =
      m * (lineInv Δ num v * kickSum Δ v) := by
  have h0 := List.all_eq_true.1 hc
    ⟨[[m * lineSign v * photonSign v]], lineNos num v, 0 :: 1 :: (photons v).map (2 + ·),
      .line outP :: .idx 1 :: .idx 0 :: .line outP :: itemWord v⟩
    (by simp [kickTerms])
  have hp := pairedF_of_closed h0
  have hW : PairedF (.site (.idx 0) :: lineWord (.idx 0) (.vec outP) v) := fun q => by
    have := hp q
    rw [← lineWord_sub, countF_idx, countF_atKick]
    simp only [List.map_cons, itemWord_factor, Item.factor, countF_prop, countF_idx] at this
    split_ifs at this ⊢ <;> omega
  have key := outer_kick Δ.dim (pair_comm hs) (pair_outP h1) hW
  simp only [kickSum, lineTrace]
  rw [key]
  simp only [kickTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.trace,
    Term.coeff, itemWord_factor, Item.factor, List.length_cons, List.length_map, lineInv,
    List.prod_cons, List.prod_nil, polyAt_cons, polyAt_nil, List.cons_append, List.nil_append,
    photonSign]
  push_cast
  refine Eq.trans (b := ((-1 : C) ^ (photons v).length * (-1) ^ (photons v).length) * _) ?_
    (by rw [sq_sign, one_mul])
  ring

/-- **The sum of the traces of the terms is the Pauli projection of the line.** -/
theorem pauliTerms_sum {v : List Point} (hv : .kick ∉ v)
    (hc : allClosed (pauliTerms num m v) = true) :
    ((pauliTerms num m v).map (Term.trace Δ)).sum = m * reading Δ num v := by
  rw [allClosed, pauliTerms, List.all_append, Bool.and_eq_true, List.all_flatMap,
    List.all_eq_true (l := List.range _)] at hc
  have key (l : List ℕ) (hl : ∀ g ∈ l, g ∈ List.range (v.length - 1)) :
      ((l.flatMap fun g => kickTerms num (if .probe ∈ v.take (g + 1) then m else -m)
        (v.insertIdx (g + 1) .kick)).map (Term.trace Δ)).sum =
      m * (l.map fun g =>
        (if .probe ∈ v.take (g + 1) then 1 else -1) * lineInv Δ num (v.insertIdx (g + 1) .kick) *
          kickSum Δ (v.insertIdx (g + 1) .kick)).sum := by
    induction l with
    | nil => simp
    | cons g l ih =>
      have hg := hl g List.mem_cons_self
      rw [List.flatMap_cons, List.map_append, List.sum_append,
        ih fun g h => hl g (List.mem_cons_of_mem _ h), kickTerms_sum hs h1 num _ (hc.2 g hg),
        List.map_cons, List.sum_cons]
      split_ifs <;> push_cast <;> ring
  rw [pauliTerms, List.map_append, List.sum_append, restTerms_sum hs h1 num m hv hc.1,
    key _ fun _ h => h, reading]
  ring

omit hs h1 in
/-- The sum of the traces of the terms of a line without external vertex is `m` times its inverse
lines times `massSum`. -/
theorem massTerms_sum (v : List Point) : ((massTerms num m v).map (Term.trace Δ)).sum =
    m * (lineInv Δ num v * massSum Δ v) := by
  simp only [massTerms, massSum, lineTrace, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Term.trace, Term.coeff, itemWord_factor, Item.factor, List.length_map, lineInv,
    List.prod_cons, List.prod_nil, polyAt_cons, polyAt_nil, List.cons_append, List.nil_append,
    photonSign]
  push_cast
  refine Eq.trans (b := ((-1 : C) ^ (photons v).length * (-1) ^ (photons v).length) * _) ?_
    (by rw [sq_sign, one_mul])
  ring

end Sum

end QED.FourLoop.LineTrace

end
