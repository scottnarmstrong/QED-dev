/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkFive
public import QED.FourLoop.LoopB.LinkWords
public import QED.FourLoop.SetFour.LoopLabelRoute

/-!
# Group IV(b): the places of the words and the places of the graphs

A `Place` of `LinkWords` says where the external photon and the derivative are in the loop of one
arrangement. The sixty places of an arrangement come in pairs that differ by the exchange of these
two; `plain` has one place of each pair.

* `Place.site`, `Place.lineOf`, `Place.code`: the five sites in the order of reading, the lines
  after them, and the number of the inner photon in `subPlace`;
* `Place.fwd`, `Place.bwd`: the two terms of `classRing E` that belong to a place, the loop read
  forward and backward. The tables `mem_fwd_bwd`, `fwd_inj`, `bwd_inj`, `disjoint_fwd_bwd` say that
  every term belongs to exactly one place;
* `placeVal`: the integral of a place over the two momenta of the loop;
* `integral_classRing_eq`: **the integral of one arrangement** as a sum over the places. It uses
  the total derivative in the loop momentum, by `integral_classRing_route`.
-/

@[expose] public section

open MeasureTheory QED.TotalProof.Lbl
open QED.FourLoop.LoopB.Labels hiding Place

namespace QED.FourLoop.LoopB.Link

/-! ### The five sites of a place -/

/-- The insertions on the line `i`, in the order of reading; `3` is the external photon and `4` the
derivative. -/
def Place.on (p : Place) (i : Fin 5) : List (Fin 5) :=
  (if i = p.fst then [3] else []) ++ if i = p.snd then [4] else []

/-- The sites of a place in the order of reading, from the last outer photon on. The outer photons
have the numbers `0, 1, 2`. -/
def Place.sites (p : Place) : List (Fin 5) :=
  2 :: (p.on 0 ++ p.on 1 ++ (if p.vert then 0 :: p.on 2 else p.on 2 ++ [0]) ++ p.on 3 ++
    1 :: p.on 4)

/-- The site number `j`. -/
def Place.site (p : Place) (j : Fin 5) : Fin 5 := p.sites.getD j 0

/-- The number of sites inside the inner photon. -/
def Place.size (p : Place) : ℕ :=
  (if p.vert then 0 :: p.on 1 ++ p.on 2 else p.on 1).length

/-- All three sites `u`, `ρ` and the outer photon are inside the inner photon. -/
def Place.far (p : Place) : Bool := p.size = 3

/-- The place among the fifteen places of `subPlace`. If three sites are inside, it is the pair of
the other two sites. -/
def Place.code (p : Place) : Labels.Place :=
  if p.size = 3 then (2, 4) else if p.size = 0 then (0, Fin.ofNat 5 (p.on 0).length) else
    (Fin.ofNat 3 p.size, Fin.ofNat 5 ((p.on 0).length + 1))

/-- The number of the site `z`. -/
def Place.find (p : Place) (z : Fin 5) : Fin 5 := Fin.ofNat 5 (p.sites.idxOf z)

/-- The photon with the number `z` of the arrangement `E`; the other sites are not changed. -/
def turnSite (E : Fin 3) (z : Fin 5) : Fin 5 :=
  if h : z.val < 3 then ((⟨z, h⟩ + E : Fin 3)).castLE (by norm_num) else z

/-- The external photon and the derivative exchanged. -/
def swapSite : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]

/-- The first photon after the site `z`, read forward or backward. -/
def Place.next (p : Place) (z : Fin 5) (back : Bool) : Fin 5 :=
  let s (n : Fin 5) := p.site (if back then p.find z - n else p.find z + n)
  if (s 1).val < 3 then s 1 else if (s 2).val < 3 then s 2 else s 3

/-- The number of photons between the external photon and the derivative. -/
def Place.gap (p : Place) : Fin 4 :=
  Fin.ofNat 4 ((List.finRange 5).countP fun j => p.find 3 < j ∧ j < p.find 4 ∧ (p.site j).val < 3)

/-- The term of `classRing` for a place. -/
def Place.fwd (p : Place) (E : Fin 3) : Fin 6 × Fin 4 × Labels.Place :=
  (![0, 4, 3, 0, 0] (turnSite E (p.next 3 false)), p.gap, (p.code.1, p.code.2 - p.find 3))

/-- The term of `classRing` for a place, with the loop read backward. -/
def Place.bwd (p : Place) (E : Fin 3) : Fin 6 × Fin 4 × Labels.Place :=
  (![1, 2, 5, 0, 0] (turnSite E (p.next 4 true)), p.gap,
    ((turnPlace p.code).1, (turnPlace p.code).2 + p.find 4))

/-- The places where the external photon comes first. -/
def plain : Finset Place := places.filter fun p => p.swap = false

/-- Whether `classRing E (E + 2)` contains a term. -/
def inClass (E : Fin 3) (x : Fin 6 × Fin 4 × Labels.Place) : Bool :=
  decide ((∃ r, Ring.source x.1 r = E + 2 ∧ x.2.1.val ≤ r.val) ∧ arr x.1 x.2.1 x.2.2 = E)

/-- The line outside the inner photon after the site number `j`, as a number of `line E`. -/
def Place.lineOf (p : Place) (j : Fin 5) : Fin 5 :=
  ![0, 3, 4, 4, 4] (Fin.ofNat 5 ((List.finRange 5).countP fun i =>
    i ≤ j ∧ 0 < i ∧ (p.site i).val < 2))

/-- The place of the two insertions for a loop without inner photon. -/
def MassPlace.toPlace (p : MassPlace) : Place :=
  ⟨false, ![0, 3, 4] p.fst, ![0, 3, 4] p.snd, p.swap⟩

/-- The places where the external photon comes first. -/
def massPlain : Finset MassPlace := massPlaces.filter fun p => p.swap = false

/-! ### The tables -/

theorem fwd_site : ∀ E : Fin 3, ∀ p ∈ plain, ∀ j,
    labWord (p.fwd E).1 (p.fwd E).2.1 (j + -p.find 3) = turnSite E (p.site j) := by
  decide +kernel

theorem bwd_site : ∀ E : Fin 3, ∀ p ∈ plain, ∀ j,
    labWord (p.bwd E).1 (p.bwd E).2.1 (j + p.find 4) =
      swapSite (turnSite E (p.site (-j))) := by
  decide +kernel

theorem mem_fwd_bwd : ∀ E : Fin 3, ∀ x, inClass E x = true ↔
    x ∈ (plain.image fun p => p.fwd E) ∪ plain.image fun p => p.bwd E := by
  decide +kernel

theorem disjoint_fwd_bwd : ∀ E : Fin 3, ∀ p ∈ plain, ∀ q ∈ plain, p.fwd E ≠ q.bwd E := by
  decide +kernel

theorem fwd_inj : ∀ E : Fin 3, ∀ p ∈ plain, ∀ q ∈ plain, p.fwd E = q.fwd E → p = q := by
  decide +kernel

theorem bwd_inj : ∀ E : Fin 3, ∀ p ∈ plain, ∀ q ∈ plain, p.bwd E = q.bwd E → p = q := by
  decide +kernel

/-- The momentum changes at the outer photons only. -/
theorem lineOf_step : ∀ p ∈ plain, ∀ j,
    (p.site (j + 1) = 0 ∧ p.lineOf j = 0 ∧ p.lineOf (j + 1) = 3) ∨
      (p.site (j + 1) = 1 ∧ p.lineOf j = 3 ∧ p.lineOf (j + 1) = 4) ∨
        (p.site (j + 1) = 2 ∧ p.lineOf j = 4 ∧ p.lineOf (j + 1) = 0) ∨
          ((p.site (j + 1) = 3 ∨ p.site (j + 1) = 4) ∧ p.lineOf j = p.lineOf (j + 1)) := by
  decide +kernel

theorem code_far : ∀ p ∈ plain, p.far = true → p.code = (2, 4) := by decide +kernel

/-! ### The numbering of the loop -/

/-- The loop numbered from another site. -/
theorem placeInt_turnBy (m : Fin 5 → Fin 4) (q : Fin 5 → E4) (r : Fin 5) (k : Fin 3)
    (j : Fin 5) : placeInt (fun i => m (i + r)) (fun i => q (i + r)) (k, j) =
      placeInt m q (k, j + r) := by
  induction r using Fin.induction generalizing j with
  | zero => simp only [Fin.isValue, add_zero]
  | succ r ih =>
    have e (i : Fin 5) : i + r.succ = i + 1 + r.castSucc := by
      rw [← Fin.coeSucc_eq_succ]
      abel
    simp only [e]
    rw [placeInt_rotate (fun i => m (i + r.castSucc)) (fun i => q (i + r.castSucc)), ih]

/-- Only the differences of the momenta matter. -/
theorem placeInt_step (m : Fin 5 → Fin 4) {q q' : Fin 5 → E4}
    (h : ∀ j, q (j + 1) - q j = q' (j + 1) - q' j) (p : Labels.Place) :
    placeInt m q p = placeInt m q' p := by
  rw [← placeInt_shift m q' (q 0 - q' 0)]
  congr 1
  have h1 (j : Fin 5) (hj : q j = q' j + (q 0 - q' 0)) :
      q (j + 1) = q' (j + 1) + (q 0 - q' 0) := by
    rw [← sub_add_cancel (q (j + 1)) (q j), h, hj]
    abel
  have h0 : q 0 = q' 0 + (q 0 - q' 0) := by abel
  funext j
  fin_cases j
  · exact h0
  · exact h1 0 h0
  · exact h1 1 (h1 0 h0)
  · exact h1 2 (h1 1 (h1 0 h0))
  · exact h1 3 (h1 2 (h1 1 (h1 0 h0)))

section Values

variable (k₁ k₃ : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4)

theorem labMom_step (w : Fin 5 → Fin 5) (hw : ∑ s, labOut k₁ k₃ (w s) = 0) (j : Fin 5) :
    labMom k₁ k₃ w (j + 1) - labMom k₁ k₃ w j = labOut k₁ k₃ (w (j + 1)) := by
  rw [Fin.sum_univ_five] at hw
  have h : labOut k₁ k₃ (w 0) = -(labOut k₁ k₃ (w 1) + labOut k₁ k₃ (w 2) +
      labOut k₁ k₃ (w 3) + labOut k₁ k₃ (w 4)) :=
    eq_neg_of_add_eq_zero_left (by rw [← hw]; abel)
  simp only [labMom, Fin.sum_univ_five]
  fin_cases j <;> simp [h, Fin.lt_def]

theorem labOut_turnSite (E : Fin 3) (r : Fin 3) (h : 3 ≤ 5) :
    labOut k₁ k₃ (turnSite E (r.castLE h)) = outMom k₁ k₃ (r + E) := by
  have h1 : turnSite E (r.castLE h) = (r + E).castLE h := by
    revert h E r
    decide
  rw [h1]
  generalize r + E = r
  fin_cases r <;> rfl

theorem sum_outMom (E : Fin 3) : outMom k₁ k₃ (2 + E) =
    -(outMom k₁ k₃ (0 + E) + outMom k₁ k₃ (1 + E)) := by
  fin_cases E <;> simp [outMom, sub_eq_neg_add]

variable {k₁ k₃} in
theorem sum_labWord (i : Fin 6) (t : Fin 4) : ∑ s, labOut k₁ k₃ (labWord i t s) = 0 := by
  have h : Function.Bijective (labWord i t) := by
    revert i t
    decide +kernel
  refine (Equiv.sum_comp (Equiv.ofBijective _ h) (labOut k₁ k₃)).trans ?_
  rw [Fin.sum_univ_five]
  simp [labOut]

/-- The five momenta of the closed loop: `x.1` before the inner photon, `x.2` for the inner photon,
and the momenta of the outer photons in the arrangement `E`. -/
def ringMom (E : Fin 3) (x : E4 × E4) : Fin 5 → E4 :=
  let c := outMom k₁ k₃
  ![x.1, x.1 + x.2, x.1 + x.2 + c (0 + E), x.1 + c (0 + E), x.1 + c (0 + E) + c (1 + E)]

/-- The momenta after the five sites. If three sites are inside the inner photon, the pair of the
other two sites sees the inner photon in the opposite direction. -/
def Place.mom {G : Type*} [AddCommGroup G] (p : Place) (v : Fin 5 → G) (j : Fin 5) : G :=
  if p.far then v (p.lineOf j) + (v 1 - v 0) else v (p.lineOf j)

/-- The momentum of the inner photon in the direction that `Place.mom` needs. -/
def Place.dir {G : Type*} [AddCommGroup G] (p : Place) (v : Fin 5 → G) : G :=
  if p.far then -(v 1 - v 0) else v 1 - v 0

theorem ringMom_step (E : Fin 3) (x : E4 × E4) {p : Place} (hp : p ∈ plain) (j : Fin 5) :
    ringMom k₁ k₃ E x (p.lineOf (j + 1)) - ringMom k₁ k₃ E x (p.lineOf j) =
      labOut k₁ k₃ (turnSite E (p.site (j + 1))) := by
  have h0 := labOut_turnSite k₁ k₃ E 0 (by norm_num)
  have h1 := labOut_turnSite k₁ k₃ E 1 (by norm_num)
  have h2 := labOut_turnSite k₁ k₃ E 2 (by norm_num)
  have h3 : labOut k₁ k₃ (turnSite E 3) = 0 := by fin_cases E <;> rfl
  have h4 : labOut k₁ k₃ (turnSite E 4) = 0 := by fin_cases E <;> rfl
  rw [sum_outMom] at h2
  obtain ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h'⟩ := lineOf_step p hp j
  · rw [h, h', h'']
    refine Eq.trans ?_ h0.symm
    simp [ringMom]
  · rw [h, h', h'']
    refine Eq.trans ?_ h1.symm
    simp [ringMom]
  · rw [h, h', h'']
    refine Eq.trans ?_ h2.symm
    simp only [ringMom, Matrix.cons_val]
    abel
  · rw [h', sub_self]
    obtain h | h := h <;> rw [h]
    exacts [h3.symm, h4.symm]

/-- The integral of a place, with the momenta `ringMom`. -/
noncomputable def placeVal (E : Fin 3) (p : Place) : ℂ :=
  ∫ x : E4 × E4, photonE x.2 * subPlace (fun j => labIdx a u ρ (turnSite E (p.site j)))
    (p.mom (ringMom k₁ k₃ E x)) (p.dir (ringMom k₁ k₃ E x)) p.code

private theorem placeVal_aux (E : Fin 3) (p : Place) (hp : p ∈ plain) :
    Integrable (fun x : E4 × E4 => photonE x.2 *
      subPlace (fun j => labIdx a u ρ (turnSite E (p.site j)))
        (p.mom (ringMom k₁ k₃ E x)) (p.dir (ringMom k₁ k₃ E x)) p.code) ∧
      placeVal k₁ k₃ a u ρ E p = placeInt (fun j => labIdx a u ρ (turnSite E (p.site j)))
        (fun j => ringMom k₁ k₃ E 0 (p.lineOf j)) p.code := by
  have h (x : E4 × E4) (j : Fin 5) : ringMom k₁ k₃ E x (p.lineOf j) =
      x.1 + ringMom k₁ k₃ E 0 (p.lineOf j) := by
    have : p.lineOf j = 0 ∨ p.lineOf j = 3 ∨ p.lineOf j = 4 := by
      revert p j
      decide +kernel
    obtain h | h | h := this <;> rw [h] <;> simp [ringMom, add_assoc]
  have h1 (x : E4 × E4) : ringMom k₁ k₃ E x 1 - ringMom k₁ k₃ E x 0 = x.2 := by simp [ringMom]
  rw [placeVal]
  cases hf : p.far
  · have hm (x : E4 × E4) : p.mom (ringMom k₁ k₃ E x) =
        fun j => x.1 + ringMom k₁ k₃ E 0 (p.lineOf j) := by
      funext j
      rw [Place.mom, hf, ite_eq_right Bool.false_ne_true, h]
    have hd (x : E4 × E4) : p.dir (ringMom k₁ k₃ E x) = x.2 := by
      rw [Place.dir, hf, ite_eq_right Bool.false_ne_true, h1]
    simp only [hm, hd]
    exact ⟨integrable_place _ _ _, rfl⟩
  · have hm (x : E4 × E4) : p.mom (ringMom k₁ k₃ E x) =
        fun j => x.1 + ringMom k₁ k₃ E 0 (p.lineOf j) + x.2 := by
      funext j
      rw [Place.mom, hf, ite_eq_left rfl, h, h1]
    have hd (x : E4 × E4) : p.dir (ringMom k₁ k₃ E x) = -x.2 := by
      rw [Place.dir, hf, ite_eq_left rfl, h1]
    simp only [hm, hd, code_far p hp hf]
    exact ⟨integrable_farPlace _ _, integral_farPlace _ _⟩

theorem integrable_placeVal (E : Fin 3) (p : Place) (hp : p ∈ plain) :
    Integrable fun x : E4 × E4 => photonE x.2 *
      subPlace (fun j => labIdx a u ρ (turnSite E (p.site j)))
        (p.mom (ringMom k₁ k₃ E x)) (p.dir (ringMom k₁ k₃ E x)) p.code :=
  (placeVal_aux k₁ k₃ a u ρ E p hp).1

theorem placeVal_eq (E : Fin 3) (p : Place) (hp : p ∈ plain) : placeVal k₁ k₃ a u ρ E p =
    placeInt (fun j => labIdx a u ρ (turnSite E (p.site j)))
      (fun j => ringMom k₁ k₃ E 0 (p.lineOf j)) p.code :=
  (placeVal_aux k₁ k₃ a u ρ E p hp).2

theorem labInt_fwd (E : Fin 3) (p : Place) (hp : p ∈ plain) :
    labInt k₁ k₃ a u ρ (labWord (p.fwd E).1 (p.fwd E).2.1) (p.fwd E).2.2 =
      placeVal k₁ k₃ a u ρ E p := by
  have e : (p.fwd E).2.2 = (p.code.1, p.code.2 + -p.find 3) := by
    rw [← sub_eq_add_neg]
    rfl
  rw [placeVal_eq k₁ k₃ a u ρ E p hp, labInt, e, ← placeInt_turnBy]
  simp only [fwd_site E p hp]
  refine placeInt_step _ (fun j => ?_) _
  rw [ringMom_step k₁ k₃ E 0 hp, ← fwd_site E p hp, add_right_comm,
    labMom_step _ _ _ (sum_labWord _ _)]

theorem labInt_bwd (E : Fin 3) (p : Place) (hp : p ∈ plain) :
    labInt k₁ k₃ a u ρ (labWord (p.bwd E).1 (p.bwd E).2.1) (p.bwd E).2.2 =
      -placeVal k₁ k₃ a ρ u E p := by
  have e : (p.bwd E).2.2 = ((turnPlace p.code).1, (turnPlace p.code).2 + p.find 4) := rfl
  have h1 (z : Fin 5) : labIdx a u ρ (swapSite z) = labIdx a ρ u z := by fin_cases z <;> rfl
  have h2 (z : Fin 5) : labOut k₁ k₃ (swapSite z) = labOut k₁ k₃ z := by fin_cases z <;> rfl
  rw [placeVal_eq k₁ k₃ a ρ u E p hp, labInt, e, ← placeInt_turnBy, ← placeInt_turn]
  simp only [bwd_site E p hp, h1]
  refine placeInt_step _ (fun j => ?_) _
  have h3 : 4 - (j + 1) + 1 = 4 - j := by abel
  have h4 : 4 - j = -(j + 1) := by
    revert j
    decide
  have h5 := ringMom_step k₁ k₃ E 0 hp (4 - (j + 1))
  rw [h3] at h5
  rw [add_right_comm, labMom_step _ _ _ (sum_labWord _ _), add_right_comm, bwd_site E p hp, h2,
    neg_sub_neg, h5, h4]

/-- **The integral of one arrangement** as a sum over the thirty places, antisymmetric in the
external photon and the derivative. -/
theorem integral_classRing_eq (E : Fin 3) :
    ∫ x : E4 × E4, photonE x.2 * classRing E 2 k₁ k₃ x.1 x.2 a u ρ =
      ∑ p ∈ plain, (placeVal k₁ k₃ a u ρ E p - placeVal k₁ k₃ a ρ u E p) := by
  refine (integral_classRing_route E 2 (E + 2) k₁ k₃ a u ρ).trans ?_
  rw [integral_classRing]
  have h (x : Fin 6 × Fin 4 × Labels.Place) : routeCoeff (E + 2) x.1 x.2.1 *
      ((if arr x.1 x.2.1 x.2.2 = E then 1 else 0) *
        labInt k₁ k₃ a u ρ (labWord x.1 x.2.1) x.2.2) =
      if inClass E x = true then labInt k₁ k₃ a u ρ (labWord x.1 x.2.1) x.2.2 else 0 := by
    simp only [routeCoeff, inClass, decide_eq_true_eq]
    split_ifs <;> simp_all
  simp only [h]
  rw [← Finset.sum_filter]
  have h1 : (Finset.univ.filter fun x => inClass E x = true) =
      (plain.image fun p => p.fwd E) ∪ plain.image fun p => p.bwd E := by
    ext x
    rw [Finset.mem_filter, mem_fwd_bwd]
    simp
  have h2 : Disjoint (plain.image fun p => p.fwd E) (plain.image fun p => p.bwd E) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, h⟩ := Finset.mem_image.1 hy
    exact disjoint_fwd_bwd E p hp q hq h.symm
  rw [h1, Finset.sum_union h2, Finset.sum_image (fun p hp q hq => fwd_inj E p hp q hq),
    Finset.sum_image (fun p hp q hq => bwd_inj E p hp q hq), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [labInt_fwd _ _ _ _ _ E p hp, labInt_bwd _ _ _ _ _ E p hp, sub_eq_add_neg]

end Values

end QED.FourLoop.LoopB.Link

end
