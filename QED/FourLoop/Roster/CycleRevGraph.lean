/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Adapted from QED/TotalProof/FurryRevGraph.lean (QED-dev, 0a752428).
This version reverses just one closed cycle with odd photon count.
"closed" and "open" in helper names denote the selected cycle and its complement.
-/
module

public import QED.FourLoop.Roster.CycleRevPerm
public import QED.TwoLoop.RoutingChange
public import QED.Frozen.WickModel.IsOnePI
import QED.ChainProof.HCCovConj

/-!
# Internal lines and connectivity under closed-cycle reversal

A fermion line outside the selected cycle keeps its ends in order. A line on the selected cycle swaps
its ends, including when the ends coincide. The correspondence fixes all photon lines
and vertices.
-/

public section

open QED.WickModel
open QED.TwoLoop.Relabel (LineCorr)
open QED.ChainProof.Conj (fermionLine_spec tail_eq_of)

namespace QED.CyclePilot

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
  {C : Contraction nf nA κ}

theorem onSelected_tail_iff (f : FermionLine C) :
    onSelected C (.inr f.tail) ↔ onSelected C (.inr f.1) := by
  rw [← fermionLine_spec f, onSelected_apply_iff]

private theorem revFermPair_closed {x y : Fin nf ⊕ Wick.FermionVertex κ}
    (hy : onSelected C y) :
    (revOne C).1.1 y = x ↔ C.1.1 x = y := by
  rw [revOne_apply_of_closed C hy, Equiv.symm_apply_eq, eq_comm]

private theorem revFermPair_open {x y : Fin nf ⊕ Wick.FermionVertex κ}
    (hx : ¬ onSelected C x) :
    (revOne C).1.1 x = y ↔ C.1.1 x = y := by
  rw [revOne_apply_of_open C hx]

open scoped Classical in
/-- The matching internal fermion line after reversing the selected cycle. -/
@[expose] noncomputable def revFermLine (f : FermionLine C) : FermionLine (revOne C) :=
  if h : onSelected C (.inr f.1) then
    ⟨f.tail, by rw [(revFermPair_closed ((onSelected_tail_iff f).mpr h)).mpr
      (fermionLine_spec f)]; rfl⟩
  else
    ⟨f.1, by rw [(revFermPair_open h).mpr (fermionLine_spec f)]; rfl⟩

theorem revFermLine_val_of_closed (f : FermionLine C) (h : onSelected C (.inr f.1)) :
    (revFermLine f).1 = f.tail := by
  simp [revFermLine, h]

theorem revFermLine_tail_of_closed (f : FermionLine C) (h : onSelected C (.inr f.1)) :
    (revFermLine f).tail = f.1 := by
  apply tail_eq_of
  rw [revFermLine_val_of_closed f h]
  exact (revFermPair_closed ((onSelected_tail_iff f).mpr h)).mpr (fermionLine_spec f)

theorem revFermLine_val_of_open (f : FermionLine C) (h : ¬ onSelected C (.inr f.1)) :
    (revFermLine f).1 = f.1 := by
  simp [revFermLine, h]

theorem revFermLine_tail_of_open (f : FermionLine C) (h : ¬ onSelected C (.inr f.1)) :
    (revFermLine f).tail = f.tail := by
  apply tail_eq_of
  rw [revFermLine_val_of_open f h]
  exact (revFermPair_open h).mpr (fermionLine_spec f)

private theorem onSelected_revFermLine_iff (f : FermionLine C) :
    onSelected (revOne C) (.inr (revFermLine f).1) ↔ onSelected C (.inr f.1) := by
  rw [onSelected_revOne_iff]
  by_cases h : onSelected C (.inr f.1)
  · rw [revFermLine_val_of_closed f h, onSelected_tail_iff]
  · rw [revFermLine_val_of_open f h]

private theorem revFermLine_revFermLine_val (f : FermionLine C) :
    (revFermLine (revFermLine f)).1 = f.1 := by
  by_cases h : onSelected C (.inr f.1)
  · rw [revFermLine_val_of_closed _ ((onSelected_revFermLine_iff f).mpr h),
      revFermLine_tail_of_closed f h]
  · rw [revFermLine_val_of_open _ (fun h' => h ((onSelected_revFermLine_iff f).mp h')),
      revFermLine_val_of_open f h]

/-- The internal fermion lines are in bijection by closed-loop reversal. -/
@[expose] noncomputable def fermEquivRevOne (C : Contraction nf nA κ) :
    FermionLine C ≃ FermionLine (revOne C) where
  toFun := revFermLine
  invFun f := ⟨(revFermLine (C := revOne C) f).1, by
    have h := (revFermLine f).2
    simpa only [revOne_revOne] using h⟩
  left_inv f := by exact Subtype.ext (revFermLine_revFermLine_val f)
  right_inv f := by
    have hval (C' C'' : Contraction nf nA κ) (e : C' = C'')
        (a : FermionLine C') (b : FermionLine C'') (hab : a.1 = b.1) :
        (revFermLine a).1 = (revFermLine b).1 := by
      subst C''
      cases Subtype.ext hab
      rfl
    apply Subtype.ext
    exact (hval C _ (revOne_revOne C).symm _ (revFermLine f) rfl).trans
      (revFermLine_revFermLine_val f)

@[simp] theorem fermEquivRevOne_apply (C : Contraction nf nA κ) (f : FermionLine C) :
    fermEquivRevOne C f = revFermLine f := rfl

open scoped Classical in
/-- The internal line correspondence, with orientation reversed on the selected cycle. -/
@[expose] noncomputable def corrRevOne (C : Contraction nf nA κ) : LineCorr C (revOne C) where
  vtx := Equiv.refl _
  line := Equiv.sumCongr (fermEquivRevOne C) (Equiv.refl _)
  rev
    | .inl f => decide (onSelected C (.inr f.1))
    | .inr _ => false
  ends_line f := by
    rcases f with f | f
    · change ((revFermLine f).tail.1, (revFermLine f).1.1) =
        if decide (onSelected C (.inr f.1)) then (f.1.1, f.tail.1)
        else (f.tail.1, f.1.1)
      by_cases h : onSelected C (.inr f.1)
      · simp [h, revFermLine_val_of_closed f h, revFermLine_tail_of_closed f h]
      · simp [h, revFermLine_val_of_open f h, revFermLine_tail_of_open f h]
    · rfl

theorem pull_revOne_inl_closed (k' : Line (revOne C) → Fin 4 → ℝ)
    (f : FermionLine C) (h : onSelected C (.inr f.1)) :
    (corrRevOne C).pull k' (.inl f) = -k' (.inl (revFermLine f)) := by
  simp only [corrRevOne, LineCorr.pull, h, decide_true, ite_true]
  rfl

theorem pull_revOne_inl_open (k' : Line (revOne C) → Fin 4 → ℝ)
    (f : FermionLine C) (h : ¬ onSelected C (.inr f.1)) :
    (corrRevOne C).pull k' (.inl f) = k' (.inl (revFermLine f)) := by
  simp only [corrRevOne, LineCorr.pull, h, decide_false, Bool.false_eq_true, ite_false]
  rfl

@[simp] theorem pull_revOne_inr (k' : Line (revOne C) → Fin 4 → ℝ) (f : PhotonLine C) :
    (corrRevOne C).pull k' (.inr f) = k' (.inr f) := rfl

private theorem ends_revOne_iff (C : Contraction nf nA κ) (f : Line C) (u w : Fin N) :
    (((corrRevOne C).line f).ends = (u, w) ∨ ((corrRevOne C).line f).ends = (w, u)) ↔
      (f.ends = (u, w) ∨ f.ends = (w, u)) := by
  have h := (corrRevOne C).ends_line f
  rcases hfe : f.ends with ⟨a, b⟩
  rw [hfe] at h
  split_ifs at h <;> rw [h] <;> simp only [corrRevOne, Equiv.refl_apply, Prod.mk.injEq]
  tauto

private theorem joined_revOne_iff (C : Contraction nf nA κ)
    (S : Set (Line (revOne C))) (u w : Fin N) :
    Joined (revOne C) S u w ↔ Joined C ((corrRevOne C).line ⁻¹' S) u w := by
  constructor
  · rintro ⟨f', hf', he⟩
    refine ⟨(corrRevOne C).line.symm f', by simpa using hf', ?_⟩
    rw [← ends_revOne_iff, Equiv.apply_symm_apply]
    exact he
  · rintro ⟨f, hf, he⟩
    exact ⟨(corrRevOne C).line f, hf, (ends_revOne_iff C f u w).mpr he⟩

theorem verticesConnected_revOne (hV : VerticesConnected C) :
    VerticesConnected (revOne C) := fun u w =>
  Relation.ReflTransGen.mono (fun a b h => (joined_revOne_iff C ∅ a b).mpr (by simpa using h))
    _ _ (hV u w)

private theorem isOnePI_revOne (hC : IsOnePI C) : IsOnePI (revOne C) := by
  obtain ⟨⟨hA₁, hA₂⟩, hV, hB⟩ := hC
  refine ⟨⟨by simpa only [revOne_apply_inl] using hA₁, hA₂⟩,
    verticesConnected_revOne hV, fun f' hf' => ?_⟩
  set f := (corrRevOne C).line.symm f'
  have hff : (corrRevOne C).line f = f' := Equiv.apply_symm_apply _ _
  have hS : (corrRevOne C).line ⁻¹' {f'} = {f} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
    exact (Equiv.eq_symm_apply _).symm
  have hR : Relation.ReflTransGen (Joined C {f}) f.ends.1 f.ends.2 := not_not.mp (hB f)
  have hR' : Relation.ReflTransGen (Joined (revOne C) {f'}) f.ends.1 f.ends.2 :=
    Relation.ReflTransGen.mono (fun a b h => (joined_revOne_iff C {f'} a b).mpr (by rwa [hS]))
      _ _ hR
  apply hf'
  have he := (ends_revOne_iff C f f.ends.1 f.ends.2).mpr (Or.inl rfl)
  rw [hff] at he
  rcases he with he | he <;> rw [he]
  · exact hR'
  · exact QED.TwoLoop.LoopBound.reflTransGen_joined_symm hR'

@[simp] theorem isOnePI_revOne_iff (C : Contraction nf nA κ) :
    IsOnePI (revOne C) ↔ IsOnePI C :=
  ⟨fun h => by simpa only [revOne_revOne] using isOnePI_revOne h, isOnePI_revOne⟩

end QED.CyclePilot

end
