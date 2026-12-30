/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertStatement
public import QED.FourLoop.PowerCounting.CutSpatial
import Mathlib.Tactic.Abel

/-!
# Routing shifts along fermion paths
-/

@[expose] public section

open QED.WickModel QED.PowerCounting QED.TwoLoop.Routing
open QED.TwoLoop.Relabel QED.GradedProof.X0 QED.ChainProof.RepsIntBB
open QED.PowerCounting.Network
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}

private def pathCoefficient (z : Option (ClosedLoop C)) : Line C → ℤ
  | .inl f => if onPath C z f.1 then 1 else 0
  | .inr _ => 0

private def pathFlow (z : Option (ClosedLoop C)) (x : Vec) (i : Line C) : Vec :=
  pathCoefficient z i • x

private def extShift (z : Option (ClosedLoop C)) (x : Vec) : Fin nf → Vec :=
  fun _ => if z = none then x else 0

private theorem flow_value (z : Option (ClosedLoop C)) (x : Vec) (f : FermionLine C) :
    pathFlow z x (.inl f) = if onPath C z f.1 then x else 0 := by
  simp only [pathFlow, pathCoefficient]
  split_ifs <;> simp

/-- The internal momentum inflow is the incoming fermion momentum minus the outgoing
fermion momentum plus the sum of the photon-slot currents. -/
theorem inflow_fields (k : Line C → Vec) (v : Fin N) :
    inflow k v = QED.PowerCounting.right k v - QED.PowerCounting.left k v + flux k v := by
  have u := place_sum (start_inj (C := C)) (fun f => k (.inl f))
    (fun t a => if t = v then a else 0) (by simp)
  have w := place_sum (stop_inj (C := C)) (fun f => k (.inl f))
    (fun t a => if t = v then a else 0) (by simp)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at u w
  rw [sum_flux, QED.PowerCounting.right, QED.PowerCounting.left, u, w,
    ← Finset.sum_sub_distrib, inflow, Fintype.sum_sum_type]
  rfl

private theorem path_flux (z : Option (ClosedLoop C)) (x : Vec) (v : Fin N) :
    flux (pathFlow z x) v = 0 := by
  simp [sum_flux, pathFlow, pathCoefficient]

private theorem incoming_balance (z : Option (ClosedLoop C)) (x : Vec)
    (t : Wick.FermionVertex κ) :
    QED.PowerCounting.right (pathFlow z x) t.1 +
      (∑ i, if ∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧ C.1.1 (.inr s) = .inl i
        then extShift z x i else 0) = if onPath C z t then x else 0 := by
  have htag := tag_around C (.inr t)
  cases ht : C.1.1 (.inr t) with
  | inl i =>
    have hno (f : FermionLine C) : start f ≠ t.1 := by
      intro he
      have hf : f.1 = t := Subtype.ext he
      have hx : (Sum.inr f.tail : SpinEnds C) = .inl i :=
        (sigma f).symm.trans (by rw [hf, ht])
      cases hx
    have hi (j : Fin nf) :
        (∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧ C.1.1 (.inr s) = .inl j) ↔ i = j := by
      refine ⟨?_, fun e => ⟨t, rfl, by rw [ht, e]⟩⟩
      rintro ⟨s, hs, hj⟩
      rw [show s = t from Subtype.ext hs, ht] at hj
      exact Sum.inl.inj hj
    rw [ht, tag_open] at htag
    rw [QED.PowerCounting.right, absent hno, zero_add]
    simp only [hi, Finset.sum_ite_eq, Finset.mem_univ, ite_true, onPath, ← htag, extShift]
    by_cases hz : z = none
    · subst z
      simp
    · simp [hz, Ne.symm hz]
  | inr u =>
    let f : FermionLine C := ⟨t, by simp [ht]⟩
    have hh (i : Fin nf) : ¬ ∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧
        C.1.1 (.inr s) = .inl i := by
      rintro ⟨s, hs, hi⟩
      rw [show s = t from Subtype.ext hs, ht] at hi
      contradiction
    have he := right_at (pathFlow z x) f
    change QED.PowerCounting.right (pathFlow z x) t.1 = pathFlow z x (.inl f) at he
    rw [he, flow_value]
    simp only [hh, ite_false, Finset.sum_const_zero, add_zero, f]

private theorem outgoing_balance (z : Option (ClosedLoop C)) (x : Vec)
    (t : Wick.FermionVertex κ) :
    QED.PowerCounting.left (pathFlow z x) t.1 +
      (∑ i, if ∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧ C.1.1 (.inl i) = .inr s
        then extShift z x i else 0) = if onPath C z t then x else 0 := by
  cases ht : C.1.1.symm (.inr t) with
  | inl i =>
    have he : C.1.1 (.inl i) = .inr t := by rw [← ht, Equiv.apply_symm_apply]
    have htag := tag_around C (.inl i)
    rw [he, tag_open] at htag
    have hno (f : FermionLine C) : stop f ≠ t.1 := by
      intro hh
      have hf : f.tail = t := Subtype.ext hh
      have hx : (Sum.inr f.1 : SpinEnds C) = .inl i :=
        C.1.1.injective ((sigma f).trans (by rw [hf, he]))
      cases hx
    have hi (j : Fin nf) :
        (∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧ C.1.1 (.inl j) = .inr s) ↔ i = j := by
      refine ⟨?_, fun e => ⟨t, rfl, by rw [← e, he]⟩⟩
      rintro ⟨s, hs, hj⟩
      rw [show s = t from Subtype.ext hs] at hj
      exact Sum.inl.inj (C.1.1.injective (he.trans hj.symm))
    rw [QED.PowerCounting.left, absent hno, zero_add]
    simp only [hi, Finset.sum_ite_eq, Finset.mem_univ, ite_true, onPath, htag, extShift]
    by_cases hz : z = none
    · subst z
      simp
    · simp [hz, Ne.symm hz]
  | inr u =>
    have he : C.1.1 (.inr u) = .inr t := by
      rw [← ht, Equiv.apply_symm_apply]
    let f : FermionLine C := ⟨u, by simp [he]⟩
    have hf : f.tail = t := Sum.inr.inj ((sigma f).symm.trans he)
    have hh (i : Fin nf) : ¬ ∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧
        C.1.1 (.inl i) = .inr s := by
      rintro ⟨s, hs, hi⟩
      rw [show s = t from Subtype.ext hs] at hi
      have hx : (Sum.inl i : SpinEnds C) = .inr u := C.1.1.injective (hi.trans he.symm)
      cases hx
    have hl := left_at (pathFlow z x) f
    rw [hf] at hl
    rw [hl, flow_value]
    simp only [hh, ite_false, Finset.sum_const_zero, add_zero]
    have hz := tag_around C (.inr u)
    rw [he] at hz
    simp only [onPath, f, hz]
    by_cases ht : tag C (.inr u) = z <;> simp [ht]

private theorem path_conserved (z : Option (ClosedLoop C)) (x : Vec) :
    IsConserved C (extShift z x) (extShift z x) 0 (pathFlow z x) := by
  intro v
  rw [inflow_fields, path_flux, add_zero, externalMomentum]
  simp only [Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
  by_cases hv : ∃ t : Wick.FermionVertex κ, t.1 = v
  · obtain ⟨t, rfl⟩ := hv
    have hi := incoming_balance z x t
    have ho := outgoing_balance z x t
    rw [show QED.PowerCounting.right (pathFlow z x) t.1 -
      QED.PowerCounting.left (pathFlow z x) t.1 +
        ((∑ i, if ∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧ C.1.1 (.inr s) = .inl i
          then extShift z x i else 0) -
        (∑ i, if ∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧ C.1.1 (.inl i) = .inr s
          then extShift z x i else 0)) =
        (QED.PowerCounting.right (pathFlow z x) t.1 +
          (∑ i, if ∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧ C.1.1 (.inr s) = .inl i
            then extShift z x i else 0)) -
        (QED.PowerCounting.left (pathFlow z x) t.1 +
          (∑ i, if ∃ s : Wick.FermionVertex κ, s.1 = t.1 ∧ C.1.1 (.inl i) = .inr s
            then extShift z x i else 0)) by abel, hi, ho, sub_self]
  · have hr (f : FermionLine C) : start f ≠ v := fun h => hv ⟨f.1, h⟩
    have hl (f : FermionLine C) : stop f ≠ v := fun h => hv ⟨f.tail, h⟩
    have hi (i : Fin nf) : ¬ ∃ s : Wick.FermionVertex κ, s.1 = v ∧
        C.1.1 (.inr s) = .inl i := fun ⟨s, hs, _⟩ => hv ⟨s, hs⟩
    have ho (i : Fin nf) : ¬ ∃ s : Wick.FermionVertex κ, s.1 = v ∧
        C.1.1 (.inl i) = .inr s := fun ⟨s, hs, _⟩ => hv ⟨s, hs⟩
    rw [QED.PowerCounting.right, QED.PowerCounting.left, absent hr, absent hl]
    simp [hi, ho]

private def chordShift (z : Option (ClosedLoop C)) : Fin (n C) → ℤ :=
  fun j => pathCoefficient z ((chordEquiv (C := C)).symm j).1

private theorem path_chord (z : Option (ClosedLoop C)) (x : Vec)
    (i : Line C) (hi : IsChord i) :
    chordMomentum (fun j => chordShift z j • x) i = pathFlow z x i := by
  exact chordMomentum_chordValues rfl (pathFlow z x) hi

/-- The unit flow around a closed fermion cycle is an integer combination of
the frozen loop-routing rows. The coefficients are its values on the chords. -/
theorem cycle_routing : CycleRouting (nf := nf) (na := na) (κ := κ) := by
  intro C z
  refine ⟨chordShift (some z), ?_⟩
  intro i
  let v : Vec := fun _ => 1
  have hc : IsConserved C 0 0 0 (pathFlow (some z) v) := by
    have hzero : extShift (some z) v = (0 : Fin nf → Vec) := by
      funext j
      simp [extShift]
    have hh := path_conserved (some z) v
    rw [hzero] at hh
    exact hh
  have h := eq_lineMomentum₂_of_isConserved hc
    (fun j hj => (path_chord (some z) v j hj).symm) i
  rw [momentum_eq, show extPart C 0 0 0 i = 0 by simp [extPart, vanish]] at h
  change pathCoefficient (some z) i • v =
    (∑ j, (coefficients C i j : ℝ) • (chordShift (some z) j • v)) + 0 at h
  rw [add_zero] at h
  have he := congrFun h 0
  simp only [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, smul_eq_mul, v, mul_one] at he
  simp only [Pi.mul_apply, mul_one] at he
  have hcast : (pathCoefficient (some z) i : ℝ) =
      ∑ j, ((coefficients C i j : ℤ) : ℝ) * (chordShift (some z) j : ℝ) := by
    exact he
  have : pathCoefficient (some z) i =
      ∑ j, coefficients C i j * chordShift (some z) j := by exact_mod_cast hcast
  exact this.symm

private theorem external_add (C : Contraction nf na κ) (po pi : Fin nf → Vec)
    (q : Fin na → Vec) (v : Vec) (t : Fin N) :
    externalMomentum C (fun j => po j + v) (fun j => pi j + v) q t =
      externalMomentum C po pi q t + externalMomentum C (fun _ => v) (fun _ => v) 0 t := by
  have hite (S : Prop) [Decidable S] (a b : Vec) :
      (if S then a + b else 0) = (if S then a else 0) + (if S then b else 0) := by
    split_ifs <;> simp
  simp only [externalMomentum, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero,
    hite, Finset.sum_add_distrib]
  abel

private theorem inflow_add' (k k' : Line C → Vec) (t : Fin N) :
    inflow (k + k') t = inflow k t + inflow k' t := by
  simp only [inflow, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> abel

/-- Shifting the open paths and the incoming and outgoing external fermion momenta
produces the conserved routing at the new external momenta with the chord shift. -/
theorem open_routing : OpenRouting (nf := nf) (na := na) (κ := κ) := by
  intro C po pi q hE hV hsum
  refine ⟨chordShift none, ?_⟩
  intro v ℓ i
  let k := lineMomentum₂ C po pi q ℓ
  have hsum' : ∑ t, externalMomentum C po pi q t = 0 :=
    by rw [sum_externalMomentum hE, hsum, sub_self]
  have hk := isConserved_lineMomentum₂ hV hsum' ℓ
  have hp : IsConserved C (fun _ => v) (fun _ => v) 0 (pathFlow none v) :=
    path_conserved none v
  have hc : IsConserved C (fun j => po j + v) (fun j => pi j + v) q
      (k + pathFlow none v) := by
    intro t
    rw [inflow_add', external_add, add_add_add_comm, hk t, hp t, add_zero]
  have hch (j : Line C) (hj : IsChord j) :
      (k + pathFlow none v : Line C → Vec) j =
        chordMomentum (fun j => ℓ j + chordShift none j • v) j := by
    rw [Pi.add_apply, show k j = chordMomentum ℓ j by simp [k, lineMomentum₂, hj],
      ← path_chord none v j hj]
    unfold chordMomentum
    split
    · rfl
    · exact add_zero 0
  have h := eq_lineMomentum₂_of_isConserved hc hch i
  rw [← h]
  cases i with
  | inl f => exact congrArg (k (.inl f) + ·) (flow_value none v f)
  | inr u => simp [pathFlow, pathCoefficient, k]

end

end QED.Textbook.Insertion

end
