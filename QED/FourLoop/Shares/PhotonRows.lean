/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Groups.LimitsC
public import QED.FourLoop.Groups.Relabel
public import QED.FourLoop.Shares.Families
public import QED.FourLoop.Roster.SourcePi

/-!
# The rows of the dressed vacuum polarization and of its insertions

The two predicates that define the photon counterterm share are invariant under a relabelling of
the vertices and decidable. In the complete table of the 64 one-particle-irreducible
vacuum-polarization graphs of order `e⁶` they select 9 and 6 rows.
-/

@[expose] public section
open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink QED.ChainProof.SetALink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.FourLoop.Shares
open QED.Graded OrderNine.Campaign OrderNine.Campaign.Source

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-! ### Invariance -/

section Relabel
variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)

theorem same_relabel (C : Contraction 0 2 κ) (s t : Fin N) :
    SamePolarizationElement (relabelK π hκ C) (π s) (π t) ↔ SamePolarizationElement C s t := by
  unfold SamePolarizationElement
  rw [← (fvMap π hκ).exists_congr_right]
  refine or_congr π.injective.eq_iff (exists_congr fun v => ?_)
  rw [← (fvMap π hκ).exists_congr_right]
  refine exists_congr fun w => and_congr ?_ (and_congr ?_ ?_)
  · exact π.injective.eq_iff
  · exact π.injective.eq_iff
  · exact cycle_relabel π hκ C (.inr v) (.inr w)

theorem inner_relabel (C : Contraction 0 2 κ) (x y : Wick.PhotonSlot κ) :
    (relabelK π hκ C).1.2 (.inr (psMap π hκ x)) = .inr (psMap π hκ y) ↔
      C.1.2 (.inr x) = .inr y := by
  have h := relabelK_snd_apply π hκ C (.inr x)
  rw [extPK_inr] at h
  rw [h, ← extPK_inr]
  exact (extPK π hκ).injective.eq_iff

theorem outer_relabel (C : Contraction 0 2 κ) (i : Fin 2) (y : Wick.PhotonSlot κ) :
    (relabelK π hκ C).1.2 (.inl i) = .inr (psMap π hκ y) ↔ C.1.2 (.inl i) = .inr y := by
  have h := relabelK_snd_apply π hκ C (.inl i)
  rw [show extPK π hκ (.inl i) = (.inl i : Fin 2 ⊕ Wick.PhotonSlot κ') from rfl] at h
  rw [h, ← extPK_inr]
  exact (extPK π hκ).injective.eq_iff

theorem order_relabel (C : Contraction 0 2 κ) (g : Grading κ) (s : Fin N)
    {_ : DecidablePred (SamePolarizationElement (relabelK π hκ C) (π s))}
    {_ : DecidablePred (SamePolarizationElement C s)} :
    ∑ t ∈ Finset.univ.filter (SamePolarizationElement (relabelK π hκ C) (π s)),
      vertexOrder (gradMap π hκ g) t =
    ∑ t ∈ Finset.univ.filter (SamePolarizationElement C s), vertexOrder g t := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp π]
  exact Finset.sum_congr rfl fun t _ =>
    if_congr (same_relabel π hκ C s t) (vertexOrder_relabel π hκ g t) rfl

theorem dressed_relabel (C : Contraction 0 2 κ) (g : Grading κ) :
    IsDressedPolarization (relabelK π hκ C) (gradMap π hκ g) ↔ IsDressedPolarization C g := by
  unfold IsDressedPolarization
  iterate 6
    rw [← (psMap π hκ).exists_congr_right]
    refine exists_congr fun _ => ?_
  rw [← π.forall_congr_right]
  simp only [← (psMap π hκ).forall_congr_right, psMap_fst, same_relabel, inner_relabel,
    outer_relabel, ne_eq, (psMap π hκ).injective.eq_iff]
  iterate 9 refine and_congr Iff.rfl ?_
  exact and_congr (Eq.congr (order_relabel π hκ C g _) rfl) Iff.rfl

theorem insertion_relabel (C : Contraction 0 2 κ) (g : Grading κ) :
    IsPolarizationInsertion (relabelK π hκ C) (gradMap π hκ g) ↔ IsPolarizationInsertion C g := by
  unfold IsPolarizationInsertion
  rw [← (ctMap π hκ).exists_congr_right, ← π.forall_congr_right]
  refine and_congr (forall_congr' fun s => ?_) (exists_congr fun t => by
    rw [gradMap, Equiv.symm_apply_apply])
  rw [← π.forall_congr_right]
  exact forall_congr' fun t => same_relabel π hκ C s t

end Relabel

/-! ### Finite search -/

variable {C : Contraction 0 2 κ} {g : Grading κ}

instance (s t : Fin N) : Decidable (SamePolarizationElement C s t) := by
  unfold SamePolarizationElement; infer_instance

/-- The fields `x, y, u, v` are all photon fields of the element of `x`, and this element and the
one of `u'` are the whole graph. -/
def Ends (C : Contraction 0 2 κ) (x y u u' v : Wick.PhotonSlot κ) : Prop :=
  SamePolarizationElement C x.1 v.1 ∧
    (∀ z : Wick.PhotonSlot κ, SamePolarizationElement C x.1 z.1 → z = x ∨ z = y ∨ z = u ∨ z = v) ∧
      ∀ w : Fin N, SamePolarizationElement C x.1 w ∨ SamePolarizationElement C u'.1 w

instance (x y u u' v : Wick.PhotonSlot κ) : Decidable (Ends C x y u u' v) := by
  unfold Ends; infer_instance

/-- The fields `u'` and `v'` are all photon fields of an element of order `e²`, and `v'` is
contracted with a field of the element of `x`, so that the graph closes. -/
def InnerEnd (C : Contraction 0 2 κ) (g : Grading κ) (x y u u' : Wick.PhotonSlot κ) : Prop :=
  ∃ v' : Wick.PhotonSlot κ, u' ≠ v' ∧ SamePolarizationElement C u'.1 v'.1 ∧
    (∀ z : Wick.PhotonSlot κ, SamePolarizationElement C u'.1 z.1 → z = u' ∨ z = v') ∧
    (∑ t, if SamePolarizationElement C u'.1 t then vertexOrder g t else 0) = 2 ∧
    ∃ v : Wick.PhotonSlot κ, C.1.2 (.inr v') = .inr v ∧ Ends C x y u u' v

instance (x y u u' : Wick.PhotonSlot κ) : Decidable (InnerEnd C g x y u u') := by
  unfold InnerEnd; infer_instance

/-- The nested form of `IsDressedPolarization`. -/
def TestDressed (C : Contraction 0 2 κ) (g : Grading κ) : Prop :=
  ∃ x : Wick.PhotonSlot κ, C.1.2 (.inl 0) = .inr x ∧ ∃ y : Wick.PhotonSlot κ,
    C.1.2 (.inl 1) = .inr y ∧ SamePolarizationElement C x.1 y.1 ∧
      ∃ u : Wick.PhotonSlot κ, SamePolarizationElement C x.1 u.1 ∧
        ∃ u' : Wick.PhotonSlot κ, C.1.2 (.inr u) = .inr u' ∧
          ¬ SamePolarizationElement C x.1 u'.1 ∧ InnerEnd C g x y u u'

instance : Decidable (TestDressed C g) := by unfold TestDressed; infer_instance

theorem dressed_iff : IsDressedPolarization C g ↔ TestDressed C g := by
  simp only [IsDressedPolarization, TestDressed, InnerEnd, Ends, Finset.sum_filter]
  constructor
  · rintro ⟨x, y, u, u', v', v, a, b, c, d, e, f, h, i, j, k, l, m, n, o⟩
    refine ⟨x, a, y, b, c, u, d, u', e, f, v', h, i, j, ?_, v, l, m, n, o⟩
    convert k
  · rintro ⟨x, a, y, b, c, u, d, u', e, f, v', h, i, j, k, v, l, m, n, o⟩
    refine ⟨x, y, u, u', v', v, a, b, c, d, e, f, h, i, j, ?_, l, m, n, o⟩
    convert k

instance : Decidable (IsDressedPolarization C g) := decidable_of_iff _ dressed_iff.symm

instance : Decidable (IsPolarizationInsertion C g) := by
  unfold IsPolarizationInsertion; infer_instance

/-! ### A finite sum of rows -/

variable {nf na K : ℕ}

section Rows
variable (T : Table nf na K) [Rooted nf na]
  (p : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}, Contraction nf na κ → Grading κ → Prop)
  [∀ {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf na κ) (g : Grading κ),
    Decidable (p C g)]

/-- The rows of a table with property `p`, which may depend on the counterterm levels. -/
def graded (N : ℕ) : List (Entry nf na K N) := (T.rows N).filter fun e => decide (p e.rep e.grad)

def gradedAt : Orbit.ListAt nf na K where
  rows N := (graded T p N).map Entry.sample
  valid := by
    rintro n r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨s.irreducible,s.degree,s.grades⟩
  distinct n := by
    rw [List.map_map]
    exact (T.checked n).sublist ((List.filter_sublist ..).map _)

/-- **An invariant decidable class of graded graphs is a finite sum of rows.** -/
theorem graded_formula (hT : T.Complete)
    (hinv : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction nf na κ) (g : Grading κ),
      p (relabelK π hκ C) (gradMap π hκ g) ↔ p C g)
    (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F) (D : Counterterms F)
    (pOut pIn : Fin nf → Fin 4 → ℝ) (kIn : Fin na → Fin 4 → ℝ)
    (hmom : ∑ i, pOut i = ∑ i, pIn i + ∑ j, kIn j)
    (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    selectedPart P Φ D nf na (fun C g => IsOnePI C ∧ p C g) K pOut pIn kIn αOut βIn μ =
      ∑ N ∈ Finset.range (K+1), ((graded T p N).map fun e => ((fermionSign e.rep : ℤ) : ℂ) *
        contractionValue P Φ D e.rep e.grad pOut pIn kIn αOut βIn μ).sum := by
  classical
  have key := (gradedAt T p).formula P Φ D _ _ _ hmom αOut βIn μ
  simp only [gradedAt,List.map_map,Function.comp_def,Entry.sample] at key
  rw [← key]
  unfold selectedPart
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun g hg => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have ho := (Finset.mem_filter.mp hg).2
  constructor
  · rintro ⟨hi,hc⟩
    obtain ⟨e,he,hh⟩ := List.mem_map.mp (hT C g hi ho).2
    obtain ⟨π,hκ,hC,hG⟩ := (identifies e.irreducible hi).mp hh
    refine ⟨e.sample,List.mem_map_of_mem (List.mem_filter.mpr ⟨he,decide_eq_true ?_⟩),π,hκ,hC,hG⟩
    subst hC hG
    exact (hinv π hκ _ _).mp hc
  · rintro ⟨r,hr,π,hκ,rfl,rfl⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have hp := of_decide_eq_true (List.mem_filter.mp he).2
    exact ⟨(isOnePI_relabelK_iff _ _ _).mpr e.irreducible,(hinv π hκ _ _).mpr hp⟩

end Rows

end QED.FourLoop.Shares
end
