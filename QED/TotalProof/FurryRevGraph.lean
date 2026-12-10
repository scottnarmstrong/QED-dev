/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.FurryRevPerm
public import QED.TwoLoop.RoutingChange
public import QED.Frozen.WickModel.IsOnePI
import QED.ChainProof.HCCovConj

/-!
# Internal lines and connectivity under closed-cycle reversal

A fermion line on an open cycle keeps its ends in order. A line on a closed cycle swaps
its ends, including when the ends coincide. The correspondence fixes all photon lines
and vertices.
-/

public section

open QED.WickModel
open QED.TwoLoop.Relabel (LineCorr)
open QED.ChainProof.Conj (fermionLine_spec tail_eq_of)

namespace QED.TotalProof

variable {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
  {C : Contraction nf nA κ}

theorem onClosedLoop_tail_iff (f : FermionLine C) :
    onClosedLoop C (.inr f.tail) ↔ onClosedLoop C (.inr f.1) := by
  rw [← fermionLine_spec f, onClosedLoop_apply_iff]

private theorem revFermPair_closed {x y : Fin nf ⊕ Wick.FermionVertex κ}
    (hy : onClosedLoop C y) :
    (revLoops C).1.1 y = x ↔ C.1.1 x = y := by
  rw [revLoops_apply_of_closed C hy, Equiv.symm_apply_eq, eq_comm]

private theorem revFermPair_open {x y : Fin nf ⊕ Wick.FermionVertex κ}
    (hx : ¬ onClosedLoop C x) :
    (revLoops C).1.1 x = y ↔ C.1.1 x = y := by
  rw [revLoops_apply_of_open C hx]

open scoped Classical in
/-- The matching internal fermion line after reversing the closed cycles. -/
@[expose] noncomputable def revFermLine (f : FermionLine C) : FermionLine (revLoops C) :=
  if h : onClosedLoop C (.inr f.1) then
    ⟨f.tail, by rw [(revFermPair_closed ((onClosedLoop_tail_iff f).mpr h)).mpr
      (fermionLine_spec f)]; rfl⟩
  else
    ⟨f.1, by rw [(revFermPair_open h).mpr (fermionLine_spec f)]; rfl⟩

theorem revFermLine_val_of_closed (f : FermionLine C) (h : onClosedLoop C (.inr f.1)) :
    (revFermLine f).1 = f.tail := by
  simp [revFermLine, h]

theorem revFermLine_tail_of_closed (f : FermionLine C) (h : onClosedLoop C (.inr f.1)) :
    (revFermLine f).tail = f.1 := by
  apply tail_eq_of
  rw [revFermLine_val_of_closed f h]
  exact (revFermPair_closed ((onClosedLoop_tail_iff f).mpr h)).mpr (fermionLine_spec f)

theorem revFermLine_val_of_open (f : FermionLine C) (h : ¬ onClosedLoop C (.inr f.1)) :
    (revFermLine f).1 = f.1 := by
  simp [revFermLine, h]

theorem revFermLine_tail_of_open (f : FermionLine C) (h : ¬ onClosedLoop C (.inr f.1)) :
    (revFermLine f).tail = f.tail := by
  apply tail_eq_of
  rw [revFermLine_val_of_open f h]
  exact (revFermPair_open h).mpr (fermionLine_spec f)

private theorem onClosedLoop_revFermLine_iff (f : FermionLine C) :
    onClosedLoop (revLoops C) (.inr (revFermLine f).1) ↔ onClosedLoop C (.inr f.1) := by
  rw [onClosedLoop_revLoops_iff]
  by_cases h : onClosedLoop C (.inr f.1)
  · rw [revFermLine_val_of_closed f h, onClosedLoop_tail_iff]
  · rw [revFermLine_val_of_open f h]

private theorem revFermLine_revFermLine_val (f : FermionLine C) :
    (revFermLine (revFermLine f)).1 = f.1 := by
  by_cases h : onClosedLoop C (.inr f.1)
  · rw [revFermLine_val_of_closed _ ((onClosedLoop_revFermLine_iff f).mpr h),
      revFermLine_tail_of_closed f h]
  · rw [revFermLine_val_of_open _ (fun h' => h ((onClosedLoop_revFermLine_iff f).mp h')),
      revFermLine_val_of_open f h]

/-- The internal fermion lines are in bijection by closed-loop reversal. -/
@[expose] noncomputable def fermEquivRevLoops (C : Contraction nf nA κ) :
    FermionLine C ≃ FermionLine (revLoops C) where
  toFun := revFermLine
  invFun f := ⟨(revFermLine (C := revLoops C) f).1, by
    have h := (revFermLine f).2
    simpa only [revLoops_revLoops] using h⟩
  left_inv f := by exact Subtype.ext (revFermLine_revFermLine_val f)
  right_inv f := by
    have hval (C' C'' : Contraction nf nA κ) (e : C' = C'')
        (a : FermionLine C') (b : FermionLine C'') (hab : a.1 = b.1) :
        (revFermLine a).1 = (revFermLine b).1 := by
      subst C''
      cases Subtype.ext hab
      rfl
    apply Subtype.ext
    exact (hval C _ (revLoops_revLoops C).symm _ (revFermLine f) rfl).trans
      (revFermLine_revFermLine_val f)

@[simp] theorem fermEquivRevLoops_apply (C : Contraction nf nA κ) (f : FermionLine C) :
    fermEquivRevLoops C f = revFermLine f := rfl

open scoped Classical in
/-- The internal line correspondence, with orientation reversed on closed fermion cycles. -/
@[expose] noncomputable def corrRevLoops (C : Contraction nf nA κ) : LineCorr C (revLoops C) where
  vtx := Equiv.refl _
  line := Equiv.sumCongr (fermEquivRevLoops C) (Equiv.refl _)
  rev
    | .inl f => decide (onClosedLoop C (.inr f.1))
    | .inr _ => false
  ends_line f := by
    rcases f with f | f
    · change ((revFermLine f).tail.1, (revFermLine f).1.1) =
        if decide (onClosedLoop C (.inr f.1)) then (f.1.1, f.tail.1)
        else (f.tail.1, f.1.1)
      by_cases h : onClosedLoop C (.inr f.1)
      · simp [h, revFermLine_val_of_closed f h, revFermLine_tail_of_closed f h]
      · simp [h, revFermLine_val_of_open f h, revFermLine_tail_of_open f h]
    · rfl

theorem pull_revLoops_inl_closed (k' : Line (revLoops C) → Fin 4 → ℝ)
    (f : FermionLine C) (h : onClosedLoop C (.inr f.1)) :
    (corrRevLoops C).pull k' (.inl f) = -k' (.inl (revFermLine f)) := by
  simp only [corrRevLoops, LineCorr.pull, h, decide_true, ite_true]
  rfl

theorem pull_revLoops_inl_open (k' : Line (revLoops C) → Fin 4 → ℝ)
    (f : FermionLine C) (h : ¬ onClosedLoop C (.inr f.1)) :
    (corrRevLoops C).pull k' (.inl f) = k' (.inl (revFermLine f)) := by
  simp only [corrRevLoops, LineCorr.pull, h, decide_false, Bool.false_eq_true, ite_false]
  rfl

@[simp] theorem pull_revLoops_inr (k' : Line (revLoops C) → Fin 4 → ℝ) (f : PhotonLine C) :
    (corrRevLoops C).pull k' (.inr f) = k' (.inr f) := rfl

private theorem ends_revLoops_iff (C : Contraction nf nA κ) (f : Line C) (u w : Fin N) :
    (((corrRevLoops C).line f).ends = (u, w) ∨ ((corrRevLoops C).line f).ends = (w, u)) ↔
      (f.ends = (u, w) ∨ f.ends = (w, u)) := by
  have h := (corrRevLoops C).ends_line f
  rcases hfe : f.ends with ⟨a, b⟩
  rw [hfe] at h
  split_ifs at h <;> rw [h] <;> simp only [corrRevLoops, Equiv.refl_apply, Prod.mk.injEq]
  tauto

private theorem joined_revLoops_iff (C : Contraction nf nA κ)
    (S : Set (Line (revLoops C))) (u w : Fin N) :
    Joined (revLoops C) S u w ↔ Joined C ((corrRevLoops C).line ⁻¹' S) u w := by
  constructor
  · rintro ⟨f', hf', he⟩
    refine ⟨(corrRevLoops C).line.symm f', by simpa using hf', ?_⟩
    rw [← ends_revLoops_iff, Equiv.apply_symm_apply]
    exact he
  · rintro ⟨f, hf, he⟩
    exact ⟨(corrRevLoops C).line f, hf, (ends_revLoops_iff C f u w).mpr he⟩

theorem verticesConnected_revLoops (hV : VerticesConnected C) :
    VerticesConnected (revLoops C) := fun u w =>
  Relation.ReflTransGen.mono (fun a b h => (joined_revLoops_iff C ∅ a b).mpr (by simpa using h))
    _ _ (hV u w)

private theorem isOnePI_revLoops (hC : IsOnePI C) : IsOnePI (revLoops C) := by
  obtain ⟨⟨hA₁, hA₂⟩, hV, hB⟩ := hC
  refine ⟨⟨by simpa only [revLoops_apply_inl] using hA₁, hA₂⟩,
    verticesConnected_revLoops hV, fun f' hf' => ?_⟩
  set f := (corrRevLoops C).line.symm f'
  have hff : (corrRevLoops C).line f = f' := Equiv.apply_symm_apply _ _
  have hS : (corrRevLoops C).line ⁻¹' {f'} = {f} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
    exact (Equiv.eq_symm_apply _).symm
  have hR : Relation.ReflTransGen (Joined C {f}) f.ends.1 f.ends.2 := not_not.mp (hB f)
  have hR' : Relation.ReflTransGen (Joined (revLoops C) {f'}) f.ends.1 f.ends.2 :=
    Relation.ReflTransGen.mono (fun a b h => (joined_revLoops_iff C {f'} a b).mpr (by rwa [hS]))
      _ _ hR
  apply hf'
  have he := (ends_revLoops_iff C f f.ends.1 f.ends.2).mpr (Or.inl rfl)
  rw [hff] at he
  rcases he with he | he <;> rw [he]
  · exact hR'
  · exact QED.TwoLoop.LoopBound.reflTransGen_joined_symm hR'

@[simp] theorem isOnePI_revLoops_iff (C : Contraction nf nA κ) :
    IsOnePI (revLoops C) ↔ IsOnePI C :=
  ⟨fun h => by simpa only [revLoops_revLoops] using isOnePI_revLoops h, isOnePI_revLoops⟩

end QED.TotalProof

end
