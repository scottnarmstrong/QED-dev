/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertGraph
public import QED.Textbook.InsertRouting
import Mathlib.Tactic.Abel

/-!
# Vertex conservation on the subdivided graph
-/

@[expose] public section

open QED.WickModel QED.Graded QED.PowerCounting QED.TwoLoop.Routing
open QED.TwoLoop.Relabel QED.ChainProof.RepsIntBB
open scoped Classical

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable (f : FermionLine C)

private theorem fermion_at_old (u : Wick.FermionVertex (appendGauge κ)) (v : Fin N)
    (h : u.1 = v.castSucc) :
    ∃ t : Wick.FermionVertex κ, oldFermion t = u ∧ t.1 = v := by
  obtain ⟨x, hx⟩ := (fermionAppend κ).surjective u
  rcases x with t | r
  · change oldFermion t = u at hx
    exact ⟨t, hx, Fin.castSucc_inj.mp ((congrArg Subtype.val hx).trans h)⟩
  · change newFermion κ = u at hx
    have he := (congrArg Subtype.val hx).trans h
    exact (Fin.castSucc_ne_last v he.symm).elim

private theorem photon_at_old (u : Wick.PhotonSlot (appendGauge κ)) (v : Fin N)
    (h : u.1 = v.castSucc) :
    ∃ s : Wick.PhotonSlot κ, oldPhoton s = u ∧ s.1 = v := by
  obtain ⟨x, hx⟩ := (photonAppend κ).surjective u
  rcases x with s | r
  · change oldPhoton s = u at hx
    exact ⟨s, hx, Fin.castSucc_inj.mp ((congrArg Sigma.fst hx).trans h)⟩
  · change newPhoton κ = u at hx
    have he := (congrArg Sigma.fst hx).trans h
    exact (Fin.castSucc_ne_last v he.symm).elim

private theorem incoming_old (i : Fin nf) (v : Fin N) :
    (∃ t : Wick.FermionVertex (appendGauge κ),
      t.1 = v.castSucc ∧ (appendInsertion C f).1.1 (.inr t) = .inl i) ↔
    (∃ t : Wick.FermionVertex κ, t.1 = v ∧ C.1.1 (.inr t) = .inl i) := by
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨t, rfl, ht⟩ := fermion_at_old u v hu
    have hn : (.inr t : SpinEnds C) ≠ .inr f.1 := by
      intro h
      have ht' := Sum.inr.inj h
      rw [ht', appendInsertion_at] at he
      cases he
    have h := appendInsertion_spin_other f (.inr t) hn
    rw [spinAppend_internal, he, ← spinAppend_external (κ := κ)] at h
    exact ⟨t, ht, (Sum.inl.inj ((spinAppend nf κ).injective h)).symm⟩
  · rintro ⟨t, ht, he⟩
    have hn : (.inr t : SpinEnds C) ≠ .inr f.1 := by
      intro h
      rw [Sum.inr.inj h, sigma] at he
      cases he
    have h := appendInsertion_spin_other f (.inr t) hn
    rw [spinAppend_internal, he, spinAppend_external] at h
    exact ⟨oldFermion t, congrArg Fin.castSucc ht, h⟩

private theorem outgoing_old (i : Fin nf) (v : Fin N) :
    (∃ t : Wick.FermionVertex (appendGauge κ),
      t.1 = v.castSucc ∧ (appendInsertion C f).1.1 (.inl i) = .inr t) ↔
    (∃ t : Wick.FermionVertex κ, t.1 = v ∧ C.1.1 (.inl i) = .inr t) := by
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨t, rfl, ht⟩ := fermion_at_old u v hu
    have hh := appendInsertion_spin_other f (.inl i) (by simp)
    rw [spinAppend_external, he, ← spinAppend_internal (nf := nf)] at hh
    exact ⟨t, ht, (Sum.inl.inj ((spinAppend nf κ).injective hh)).symm⟩
  · rintro ⟨t, ht, he⟩
    have h := appendInsertion_spin_other f (.inl i) (by simp)
    rw [spinAppend_external, he, spinAppend_internal] at h
    exact ⟨oldFermion t, congrArg Fin.castSucc ht, h⟩

private theorem light_old (i : Fin na) (v : Fin N) :
    (∃ s : Wick.PhotonSlot (appendGauge κ),
      s.1 = v.castSucc ∧ (appendInsertion C f).1.2 (.inl i.castSucc) = .inr s) ↔
    (∃ s : Wick.PhotonSlot κ, s.1 = v ∧ C.1.2 (.inl i) = .inr s) := by
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨s, rfl, hs⟩ := photon_at_old u v hu
    have h := appendInsertion_light_other f (.inl i)
    rw [lightAppend_external, he, ← lightAppend_internal (na := na)] at h
    exact ⟨s, hs, (Sum.inl.inj ((lightAppend na κ).injective h)).symm⟩
  · rintro ⟨s, hs, he⟩
    have h := appendInsertion_light_other f (.inl i)
    rw [lightAppend_external, he, lightAppend_internal] at h
    exact ⟨oldPhoton s, congrArg Fin.castSucc hs, h⟩

/-- At an original vertex the external momentum is unchanged after insertion
of a photon with zero transfer. -/
theorem appendInsertion_external_old (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (v : Fin N) :
    externalMomentum (appendInsertion C f) po pi (Fin.snoc q 0) v.castSucc =
      externalMomentum C po pi q v := by
  simp only [externalMomentum, incoming_old f, outgoing_old f]
  congr 1
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ite_self, add_zero, light_old f]

private theorem fermion_at_new (u : Wick.FermionVertex (appendGauge κ))
    (h : u.1 = Fin.last N) : u = newFermion κ := Subtype.ext h

/-- No external momentum flows into the added vertex except the zero momentum
of the distinguished photon. -/
theorem appendInsertion_external_new (po pi : Fin nf → Vec) (q : Fin na → Vec) :
    externalMomentum (appendInsertion C f) po pi (Fin.snoc q 0) (Fin.last N) = 0 := by
  have hi (i : Fin nf) : ¬ ∃ t : Wick.FermionVertex (appendGauge κ),
      t.1 = Fin.last N ∧ (appendInsertion C f).1.1 (.inr t) = .inl i := by
    rintro ⟨t, ht, he⟩
    rw [fermion_at_new t ht, appendInsertion_new] at he
    cases he
  have ho (i : Fin nf) : ¬ ∃ t : Wick.FermionVertex (appendGauge κ),
      t.1 = Fin.last N ∧ (appendInsertion C f).1.1 (.inl i) = .inr t := by
    rintro ⟨t, ht, he⟩
    rw [fermion_at_new t ht] at he
    have h := appendInsertion_spin_other f (.inl i) (by simp)
    rw [spinAppend_external, he, ← spinAppend_new (nf := nf)] at h
    have hh := (spinAppend nf κ).injective h
    cases hh
  have hq (i : Fin na) : ¬ ∃ s : Wick.PhotonSlot (appendGauge κ),
      s.1 = Fin.last N ∧ (appendInsertion C f).1.2 (.inl i.castSucc) = .inr s := by
    rintro ⟨s, hs, he⟩
    obtain ⟨x, hx⟩ := (photonAppend κ).surjective s
    rcases x with t | u
    · have hh := (congrArg Sigma.fst hx).trans hs
      exact (Fin.castSucc_ne_last _ hh).elim
    · change newPhoton κ = s at hx
      rw [← hx] at he
      have h := appendInsertion_light_other f (.inl i)
      rw [lightAppend_external, he, ← lightAppend_new_internal (na := na)] at h
      have hh := (lightAppend na κ).injective h
      cases hh
  simp only [externalMomentum, hi, ho, ite_false, Finset.sum_const_zero, zero_add, sub_zero]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hq, ite_false, ite_self,
    Finset.sum_const_zero, add_zero]

/-- The original line supplying the momentum of a subdivided graph's line. -/
def sourceLine (i : Line (appendInsertion C f)) : Line C :=
  match (lineAppend f).symm i with
  | .inl j => j
  | .inr _ => .inl f

/-- Each old-line representative takes the original line momentum. -/
@[simp] theorem sourceLine_old (i : Line C) : sourceLine f (oldLine f i) = i := by
  rw [← lineAppend_old]
  simp [sourceLine]

/-- The additional segment of the split line has the same momentum as the original line. -/
@[simp] theorem sourceLine_new : sourceLine f (newLine f) = .inl f := by
  rw [← lineAppend_new]
  simp [sourceLine]

/-- Extend a line assignment by duplicating the split momentum. -/
def extendMom (k : Line C → Vec) (i : Line (appendInsertion C f)) : Vec := k (sourceLine f i)
/-- Restrict to the representatives of all old lines. -/
def restrictMom (k : Line (appendInsertion C f) → Vec) (i : Line C) : Vec := k (oldLine f i)

private theorem inflow_insert_old (k : Line C → Vec) (v : Fin N) :
    inflow (extendMom f k) v.castSucc = inflow k v := by
  unfold inflow
  rw [← Equiv.sum_comp (lineAppend f), Fintype.sum_sum_type]
  simp only [Fintype.sum_unique (ι := Unit)]
  rw [show (default : Unit) = () from rfl]
  simp only [lineAppend_old, lineAppend_new, extendMom, sourceLine_old, sourceLine_new,
    newLine_ends, Fin.castSucc_inj, Ne.symm (Fin.castSucc_ne_last v), ite_false, zero_sub]
  let d := -(if f.tail.1 = v then k (.inl f) else 0)
  have h (i : Line C) :
      ((if (oldLine f i).ends.2 = v.castSucc then k i else 0) -
        (if (oldLine f i).ends.1 = v.castSucc then k i else 0)) +
        (if i = .inl f then d else 0) =
      (if i.ends.2 = v then k i else 0) - (if i.ends.1 = v then k i else 0) := by
    by_cases hi : i = .inl f
    · subst i
      rw [oldLine_ends_marked]
      simp [Line.ends, d, Ne.symm (Fin.castSucc_ne_last v), sub_eq_add_neg]
      split_ifs <;> simp_all
    · rw [oldLine_ends_other f i hi]
      simp [hi]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hh
  exact hh

private theorem inflow_insert_new (k : Line (appendInsertion C f) → Vec) :
    inflow k (Fin.last N) = k (newLine f) - k (oldLine f (.inl f)) := by
  unfold inflow
  rw [← Equiv.sum_comp (lineAppend f), Fintype.sum_sum_type]
  simp only [Fintype.sum_unique (ι := Unit)]
  rw [show (default : Unit) = () from rfl]
  simp only [lineAppend_old, lineAppend_new, newLine_ends, Fin.castSucc_ne_last,
    ite_true, ite_false, sub_zero]
  have h (i : Line C) :
      ((if (oldLine f i).ends.2 = Fin.last N then k (oldLine f i) else 0) -
        (if (oldLine f i).ends.1 = Fin.last N then k (oldLine f i) else 0)) =
          if i = .inl f then -k (oldLine f (.inl f)) else 0 := by
    by_cases hi : i = .inl f
    · subst i
      simp [oldLine_ends_marked]
    · simp [oldLine_ends_other f i hi, hi]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel

/-- Every conserved line assignment on the original graph extends to a conserved
assignment on the split graph by using the original momentum on both segments. -/
theorem appendInsertion_extend_conserved (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (k : Line C → Vec) (hk : IsConserved C po pi q k) :
    IsConserved (appendInsertion C f) po pi (Fin.snoc q 0) (extendMom f k) := by
  intro v
  rcases Fin.eq_castSucc_or_eq_last v with ⟨u, rfl⟩ | rfl
  · rw [inflow_insert_old, appendInsertion_external_old]
    exact hk u
  · rw [inflow_insert_new, appendInsertion_external_new]
    simp [extendMom]

private theorem extend_restrict (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (w : Line (appendInsertion C f) → Vec)
    (hw : IsConserved (appendInsertion C f) po pi (Fin.snoc q 0) w) :
    extendMom f (restrictMom f w) = w := by
  have he := hw (Fin.last N)
  rw [inflow_insert_new, appendInsertion_external_new, add_zero, sub_eq_zero] at he
  funext i
  obtain ⟨j, rfl⟩ := (lineAppend f).surjective i
  rcases j with g | u
  · rw [lineAppend_old]
    simp [extendMom, restrictMom]
  · have hu : u = () := Subsingleton.elim _ _
    subst u
    rw [lineAppend_new]
    simp [extendMom, restrictMom, he]

/-- A conserved momentum assignment on the split graph restricts to a conserved
assignment on the old graph, because both segments carry the same momentum. -/
theorem appendInsertion_restrict_conserved (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (w : Line (appendInsertion C f) → Vec)
    (hw : IsConserved (appendInsertion C f) po pi (Fin.snoc q 0) w) :
    IsConserved C po pi q (restrictMom f w) := by
  intro v
  rw [← inflow_insert_old f (restrictMom f w), extend_restrict f po pi q w hw,
    ← appendInsertion_external_old]
  exact hw v.castSucc

/-- The labelled ordinary insertion supplies the conserved-assignment
correspondence needed for the integer-affine loop-coordinate change. -/
def appendInsertion_surgery (po pi : Fin nf → Vec) (q : Fin na → Vec) :
    RoutingSurgery C (appendInsertion C f) po pi q where
  old := sourceLine f
  sign := fun _ => 1
  new := oldLine f
  extend k hk := by
    simp only [one_smul]
    exact appendInsertion_extend_conserved f po pi q k hk
  restrict w hw := by
    simp only [one_smul]
    exact appendInsertion_restrict_conserved f po pi q w hw
  left k _ := by funext i; simp
  right w hw := by
    simp only [one_smul]
    exact extend_restrict f po pi q w hw

/-- The actual ordinary labelled insertion has an integer unimodular affine change
of the frozen loop momenta, with the momentum of the split line duplicated. -/
theorem appendInsertion_affine (po pi : Fin nf → Vec) (q : Fin na → Vec)
    (hc : IsOnePI C) (hm : ∑ i, po i = ∑ i, pi i + ∑ j, q j) :
    ∃ (M : Matrix (Fin (n C)) (Fin (n C)) ℤ) (c : Fin (n C) → Vec),
      IsUnit M.det ∧ ∀ (x : Loops (n C)) (i : Line (appendInsertion C f)),
        lineMomentum₂ C po pi q x (sourceLine f i) =
          lineMomentum₂ (appendInsertion C f) po pi (Fin.snoc q 0) (matAct M x + c) i := by
  have hB := appendInsertion_onePI f hc
  have hsum : ∑ v, externalMomentum C po pi q v = 0 := by
    rw [sum_externalMomentum hc.1, hm, sub_self]
  have hsum' : ∑ v, externalMomentum (appendInsertion C f) po pi (Fin.snoc q 0) v = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [appendInsertion_external_old, appendInsertion_external_new, add_zero, hsum]
  obtain ⟨M, c, hM, h⟩ := routing_insertion C (appendInsertion C f) po pi q
    (appendInsertion_surgery f po pi q) hc.2.1 hB.2.1 hsum hsum' rfl
    (appendInsertion_loops f hc)
  exact ⟨M, c, hM, fun x i => by simpa only [appendInsertion_surgery, one_smul] using h x i⟩

end

end QED.Textbook.Insertion

end
