/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.LoopJointSub

/-!
# The places of the inner photon and the three arrangements

The subtracted loop `Joint.subFive` has fifteen terms, one for each place of the inner photon. In
a loop with four sites and one derivative the inner photon separates one of the three outer
photons from the two others. This gives three arrangements.

* `Place`, `subPlace`: the places and their terms, with `subFive_eq`;
* `sitePhoton`: the photon at a site, with `wordSite_eq`;
* `arr`: the arrangement of a place;
* `routeCoeff`: the coefficient of a word if the external momentum leaves the loop at a given
  photon, with `routeCoeff_two`;
* `classRing`: the words of one arrangement;
* `subRing_eq`: `Joint.subRing` is the sum over the three arrangements.
-/

@[expose] public section

open QED.TotalProof.Lbl

namespace QED.FourLoop.LoopB.Labels

open QED.FourLoop.Ring

/-- The places of the inner photon: around no site, one site or two sites, from the site `j`. For
no site the photon begins and ends on the line `j`, which follows the site `j`. -/
abbrev Place := Fin 3 × Fin 5

/-- One of the fifteen terms of `Joint.subFive`. -/
noncomputable def subPlace (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) (p : Place) : ℂ :=
  ![five (fun i => gammaE (m i))
      (Function.update (props P) p.2 (propE (P p.2) * Joint.selfSub (P p.2) l * propE (P p.2))),
    five (Function.update (fun i => gammaE (m i)) p.2
      (Joint.vertSub (gammaE (m p.2)) (P (p.2 - 1)) (P p.2) l)) (props P),
    pairFive (fun i => gammaE (m i)) P l p.2] p.1

/-- The subtracted loop is the sum over the places. -/
theorem subFive_eq (m : Fin 5 → Fin 4) (P : Fin 5 → E4) (l : E4) :
    Joint.subFive m P l = ∑ p : Place, subPlace m P l p := by
  rw [Joint.subFive, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_three]
  rfl

/-- The photon at a site of the word `(i, t)`; none at the site of the external photon and at the
site of the derivative. -/
def sitePhoton (i : Fin 6) (t : Fin 4) : Fin 5 → Option (Fin 3) :=
  Fin.insertNth (α := fun _ => Option (Fin 3)) t.succ none
    (Fin.cons none fun r => some (source i r))

/-- The index at a site with a photon is the index of this photon. -/
theorem wordSite_eq {i : Fin 6} {t : Fin 4} {j : Fin 5} {r : Fin 3}
    (h : sitePhoton i t j = some r) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    wordSite i t a u ρ j = a r := by
  rw [sitePhoton] at h
  rw [wordSite]
  induction j using Fin.succAboveCases t.succ with
  | x => simp at h
  | p j =>
    rw [Fin.insertNth_apply_succAbove] at h ⊢
    induction j using Fin.cases with
    | zero => simp at h
    | succ j =>
      rw [Fin.cons_succ, Option.some_inj] at h
      rw [Fin.cons_succ, h]

/-- The word has the photons in the cyclic order `0, 1, 2`. -/
def forward (i : Fin 6) : Bool := i = 0 ∨ i = 3 ∨ i = 4

/-- The next photon from the site `j` on, forwards. -/
def nextPhoton (i : Fin 6) (t : Fin 4) (j : Fin 5) : Fin 3 :=
  ((sitePhoton i t j).orElse fun _ => (sitePhoton i t (j + 1)).orElse fun _ =>
    sitePhoton i t (j + 2)).getD 0

/-- The next photon from the site `j` on, backwards. -/
def lastPhoton (i : Fin 6) (t : Fin 4) (j : Fin 5) : Fin 3 :=
  ((sitePhoton i t j).orElse fun _ => (sitePhoton i t (j - 1)).orElse fun _ =>
    sitePhoton i t (j - 2)).getD 0

/-- **The arrangement of a place**: the photon that the inner photon separates from the two
others. If the inner photon encloses no photon, it is the next photon behind it in the cyclic
order `0, 1, 2`. If it encloses two photons, it is the third one; the sum of the three is `0` in
`Fin 3`. -/
def arr (i : Fin 6) (t : Fin 4) (p : Place) : Fin 3 :=
  let s := if p.1 = 0 then [] else if p.1 = 1 then [p.2] else [p.2, p.2 + 1]
  match s.filterMap (sitePhoton i t) with
  | [] => bif forward i then nextPhoton i t (p.2 + if p.1 = 2 then 2 else 1)
      else lastPhoton i t (if p.1 = 0 then p.2 else p.2 - 1)
  | [a] => a
  | a :: b :: _ => 0 - a - b

/-- The coefficient of the derivative on the line `t`, if the external momentum leaves the loop at
the photon `c`. -/
def routeCoeff (c : Fin 3) (i : Fin 6) (t : Fin 4) : ℂ :=
  if ∃ r, source i r = c ∧ t.val ≤ r.val then 1 else 0

/-- The coefficient `wordCoeff` belongs to the photon `2`. -/
theorem routeCoeff_two (i : Fin 6) (t : Fin 4) : routeCoeff 2 i t = wordCoeff i t := rfl

/-- **The words of the arrangement `E`**, if the external momentum leaves the loop at the photon
`c`. The propagator of the inner photon is not included. -/
noncomputable def classRing (E c : Fin 3) (k₁ k₃ L l : E4) : SoftTensor := fun a u ρ =>
  ∑ i : Fin 6, ∑ t : Fin 4, routeCoeff c i t * ∑ p : Place, if arr i t p = E then
    subPlace (wordSite i t a u ρ) (fun j => L + wordMom i t k₁ k₃ j) l p else 0

/-- **The subtracted loop is the sum over the three arrangements.** -/
theorem subRing_eq (k₁ k₃ L l : E4) (a : Fin 3 → Fin 4) (u ρ : Fin 4) :
    Joint.subRing k₁ k₃ L l a u ρ = ∑ E, classRing E 2 k₁ k₃ L l a u ρ := by
  simp only [classRing, Joint.subRing]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← Finset.mul_sum, Finset.sum_comm]
  rw [routeCoeff_two, subFive_eq]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by simp

end QED.FourLoop.LoopB.Labels

end
