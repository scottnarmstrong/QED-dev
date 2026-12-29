/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.ReferenceAgreement
public import QED.FourLoop.GroupV.SetThreeFamily
public import QED.FourLoop.GroupV.Link.AllSets

/-!
# The link of set 3
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop
open QED.ChainPilot.KS (Physical)
open QED.ChainProof
open QED.ChainProof.SetEFixed (EntryLim VertexFun)
open QED.OpenCatalogue.Routing (Soft Regular)
open Filter Topology
open scoped Classical
open QED QED.WickModel QED.OrderNine QED.FourLoop QED.Graded
open QED.ChainProof.SetESplit
open QED.ChainProof QED.ChainProof.SetEEnum QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2
open QED.FourLoop.GroupV (linePosition orderOn crossingCount IsSides)
open QED.ChainProof.SetCLink (RepC)
open QED.FourLoop.GroupV (IsSides)
open QED.ChainProof QED.ChainProof.SetEEnum QED.ChainProof.Conj QED.ChainProof.GradedMirror
open QED.ChainProof.SetALink (fvt fstep)
open QED.ChainProof.SetCLink (toFN RepC)
open QED.TwoLoop.Relabel
open QED.OpenCatalogue.Routing
open QED QED.FourLoop

namespace QED.FourLoop.GroupV.Link

noncomputable section

/-- The vertex of the graphs of set 3, at the Feynman prescription `ε`. -/
private def setThreeVertex (P : Params) (D : Ct) (ε : ℝ) : VertexFun :=
  fun p' p => Graded.familyVertex {P with ε} (electronFlavors P) D
    (fun C g => IsOnePI C ∧ GroupV.IsSides 1 1 2 C g) 9 p' p

/-- `V` is the limit `ε → 0⁺` of the vertex of the graphs of set 3. -/
private def IsSetThreeVertexLimit (P : Params) (D : Ct) (p' p : Momentum) (V : Vertex) :=
  IsPartsVertexLimit P (fun _ : Unit => D)
    (fun (_ : Unit) {_ _} C g => GroupV.IsSides 1 1 2 C g) p' p V

/-- The conditions at the first two orders hold after the subtraction of the vacuum polarization
part. -/
private def LowerConditions : Prop :=
  ∀ P D s, Physical P → lower P D → ThreeLoop.IsVPShareOnShell P (electronFlavors P) D s →
    IsOnShellTwo P (ThreeLoop.noLoopRemainder D s)

/-- The vertex of the graphs of set 3 is the sum over its catalogue. -/
private def SetThreeSum : Prop := ∀ P D, Physical P → setThreeVertex P D = setVertex 2 P D

/-- The vertex of the graphs of set 3 is regular near the shell. -/
private def SetVertexRegular : Prop := ∀ P D, Physical P → Regular P.m (setVertex 2 P D)

/-- The vertex of the graphs of set 3 is mirror symmetric. -/
private def SetThreeMirror : Prop := ∀ P D, Physical P →
    IsMirrorRel P.m (EntryLim (setThreeVertex P D))

private theorem isSetThreeVertexLimit_iff (P : Params) (D : Ct) (p' p : Momentum) (V : Vertex) :
    IsSetThreeVertexLimit P D p' p V ↔ EntryLim (setThreeVertex P D) p' p V := by
  simp only [IsSetThreeVertexLimit, IsPartsVertexLimit, Fintype.sum_unique, setThreeVertex,
      EntryLim]

/-- A regular, mirror symmetric vertex with the magnetic moment `y` has form factors, and the
moment is close to `y` near zero momentum transfer. -/
private theorem isCloseTo_of_soft {P : Params} (hp : Physical P) {X : ℝ → VertexFun} (hr :
    Regular P.m X)
    (hm : IsMirrorRel P.m (EntryLim X)) {y : ℂ} (hy : Soft P.m X y) {r : ℝ} (h : 0 < r) :
    ∃ Q > 0, ∀ p' p, shell P.m Q p' p →
      (∃ V, EntryLim X p' p V) ∧
      ∀ V, EntryLim X p' p V → test P p' p V (fun z => ‖z - momentUnit P y‖ < r) := by
  have ht := ((hr.pauli hy P.e).const_mul (256 * (Real.pi : ℂ)^8)).div_const ((P.e : ℂ)^8)
  have hne := Complex.ofReal_ne_zero.mpr hp.he
  rw [show 256 * (Real.pi : ℂ)^8 * ((P.e : ℂ)⁻¹ * y) / (P.e : ℂ)^8 = momentUnit P y by
    unfold momentUnit OpenCatalogue.Routing.unit4
    field_simp] at ht
  obtain ⟨q,hq,hq'⟩ := TwoLoop.PauliZero.tendsto_nhdsWithin_Ioi_iff_uniform.mp ht _ h
  refine ⟨q,hq,?_⟩
  rintro p' p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have pair : IsPairQ P.m p' p := ⟨h₁,h₂,h₃,h₄,h₅⟩
  refine ⟨hr.cov.exists' p' p pair, fun V hv => ?_⟩
  have hform := OneLoop.existsUnique_isFormFactorPair_of_mirror hp.he hp.hm.ne' h₁ h₂ h₅
    (hr.cov.isLittleGroupCovariant pair hv)
    (hr.cov.isMirrorSymmetric_of_mirrorRel hm pair hv)
  refine ⟨hform.exists, fun F hF => ?_⟩
  have hs := congrArg Prod.snd (OneLoop.eq_formFactorProj_of_isFormFactorPair
    hp.he hp.hm.ne' h₁ h₂ h₅ hF)
  simp only at hs
  rw [observable, hs, hr.cov.formFactorProj₂_eq_pauliAtCanonical pair hv]
  exact hq' _ h₅ h₆

private theorem first_congr {P : Params} {D E : Ct}
    (h : QED.Numerical.Level.Agree D E 1) (hd : GroupV.openConditions P D 1) :
    GroupV.openConditions P E 1 := by
  obtain ⟨hs, hv⟩ := hd
  have hs' : IsShellZero P.m (fun ε p a b =>
      selfEnergySelPart {P with ε} (flavors P) D GroupV.openSelf (flavors P).openLine 1 p a b) := hs
  have hv' : IsChargeZero P.m (fun ε p μ =>
      familyVertex {P with ε} (flavors P) D GroupV.openVertex (2*1+1) p p μ) := hv
  constructor
  · exact hs'.congr fun p a b => Eventually.of_forall fun ε => by
      simp only [selfEnergySelPart, Matrix.of_apply]
      rw [Graded.selectedPart_congr _ _ D E 1 0 _ _
        (fun f k hk => h.1 f k (by omega)) (fun k hk => h.2 k (by omega))]
  · exact hv'.congr fun p μ => Eventually.of_forall fun ε => by
      ext a b
      simp only [familyVertex, Matrix.of_apply]
      rw [Graded.selectedPart_congr _ _ D E 1 1 _ _
        (fun f k hk => h.1 f k (by omega)) (fun k hk => h.2 k (by omega))]

private theorem openConditions_noLoopRemainder {P : Params} (hp : Physical P) {D : Ct} (hd :
    lower P D)
    (s : ℝ × ℝ × ℝ) : GroupV.openConditions P (ThreeLoop.noLoopRemainder D s) 1 := by
  obtain ⟨X,hX⟩ := PowerCounting.Origin.exists_through hp.toRegulated
  have hag := hp.toRegulated.agree hX.lower hd
  let a : GroupV.Allocation := ⟨s, 0, 0, 0⟩
  refine first_congr ?_ (GroupV.openConditions_remainder_one (x := a) hX)
  constructor
  · intro f k hk
    obtain rfl : k = 0 := by omega
    exact hag.1 f 0 (by decide)
  · intro k hk
    obtain rfl : k = 0 := by omega
    exact hag.2 0 (by decide)

private theorem lowerConditions : LowerConditions := by
  intro P D s hp hd hs j hj hj'
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · exact openConditions_noLoopRemainder hp hd s
  · have h₁ := GradedProof.RPi4.leptonFlavors_sum_coeff P noHeavy hp.ha (fun i => i.elim0)
    have h₂ := GradedProof.RPi4.leptonFlavors_sum_coeff_mass P noHeavy hp.hb (fun i => i.elim0)
    have ht := (hd.2 2 (by decide) le_rfl).1 (flavors P).openLine rfl
    exact noLoop_onShell P (flavors P) D hp.hm h₁ h₂ ht.1 ht.2 hs

section

variable {N : ℕ} {κ κ' : Fin N → QED.Wick.VertexKind}

variable (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) (g : Graded.Grading κ)

private theorem position_relabel (t : Fin N) :
    linePosition (relabelK π hκ C) (π t) = linePosition C t := by
  rw [linePosition, seLine_relabelK, idxOf_map_perm]
  rfl

private theorem order_as_sum (S : ℕ → Prop) [DecidablePred S] :
    orderOn C g S = ∑ t, if S (linePosition C t) then OpenCatalogue.cost g t else 0 := rfl

private theorem order_relabel (S : ℕ → Prop) [DecidablePred S] :
    orderOn (relabelK π hκ C) (gradMap π hκ g) S = orderOn C g S := by
  rw [order_as_sum, order_as_sum]
  symm
  apply Fintype.sum_equiv π
  intro t
  rw [position_relabel, OpenCatalogue.cost_map]

private theorem crossing_relabel (t : Fin N) :
    crossingCount (relabelK π hκ C) (π t) = crossingCount C t := by
  rw [crossingCount, crossingCount, Finset.card_filter, Finset.card_filter]
  symm
  apply Fintype.sum_equiv (psMap π hκ)
  intro a
  simp only [psMap_fst, position_relabel, relabelK_snd_inr']
  cases C.1.2 (.inr a) with
  | inl v => rw [extPK_inl]; rfl
  | inr b =>
    simp only [extPK_inr, Sum.elim_inr, psMap_fst, position_relabel]
    split
    · exact ite_eq_left ‹_›
    · exact ite_eq_right ‹_›

private theorem sides_relabel {z l r : ℕ} (h : IsSides z l r C g) :
    IsSides z l r (relabelK π hκ C) (gradMap π hκ g) := by
  obtain ⟨ho,x,hx,hk,hc,hs⟩ := h
  refine ⟨isOpenLineOnly_relabelK π hκ ho, psMap π hκ x, ?_, ?_, ?_, ?_⟩
  · simpa only [extPK_inl, hx, extPK_inr] using relabelK_snd_apply π hκ C (.inl 0)
  · rw [psMap_fst, hκ, hk]
  · rw [psMap_fst, crossing_relabel, hc]
  · simp only [psMap_fst, position_relabel, order_relabel]
    exact hs

private theorem sides_relabel_iff (z l r : ℕ) :
    IsSides z l r (relabelK π hκ C) (gradMap π hκ g) ↔ IsSides z l r C g := by
  refine ⟨fun h => ?_, sides_relabel _ _ _ _⟩
  have hi : ∀ t, κ (π.symm t) = κ' t := fun t =>
    (hκ (π.symm t)).symm.trans (by rw [Equiv.apply_symm_apply])
  have hb := sides_relabel π.symm hi _ _ h
  have hg : gradMap π.symm hi (gradMap π hκ g) = g := by
    apply OpenCatalogue.determined
    funext t
    have hcost := OpenCatalogue.cost_map π.symm hi (gradMap π hκ g) (π t)
    rw [Equiv.symm_apply_apply, OpenCatalogue.cost_map] at hcost
    exact hcost
  rwa [OpenCatalogue.back, hg] at hb

open QED.ChainProof.SetCLink (RepC)

/-- A representative of an orbit as an entry of the catalogue. -/
private def toCatalogueEntry (R : RepC N) : CatalogueEntry 1 := ⟨N, R.kinds, R.rep, R.grad⟩

private theorem line_range {K : ℕ} (hK : 0 < K) {R : RepC N} (hr : R ∈ OpenCatalogue.entries K N) :
    seLine R.rep = List.finRange N := by
  have he := (OpenCatalogue.entry_props hK R hr).2.2.2.2
  apply List.map_injective_iff.mpr (Fin.val_injective (n := N))
  rw [he]
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private theorem position_range {K : ℕ} (hK : 0 < K) {R : RepC N} (hr :
    R ∈ OpenCatalogue.entries K N)
    (t : Fin N) : linePosition R.rep t = t.val := by
  rw [linePosition, line_range hK hr, List.idxOf_finRange]

private theorem probe_eq {R : RepC N} {x : QED.Wick.PhotonSlot R.kinds}
    (hx : R.rep.1.2 (.inl 0) = .inr x) : externalPosition (toCatalogueEntry R) = x.1.val := by
  unfold externalPosition toCatalogueEntry
  rw [hx]
  rfl

private theorem probe_cost {R : RepC N} {x : QED.Wick.PhotonSlot R.kinds}
    (hx : R.rep.1.2 (.inl 0) = .inr x) :
    externalOrder (toCatalogueEntry R) = OpenCatalogue.cost R.grad x.1 := by
  rw [externalOrder, probe_eq hx]
  change (∑ i : Fin N, if i.val = x.1.val then OpenCatalogue.cost R.grad i else 0) = _
  rw [Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _) (fun b _ h =>
    ite_eq_right (fun he => h (Fin.ext he))), ite_eq_left rfl]

private theorem cost_one (g : Graded.Grading κ) (t : Fin N) :
    OpenCatalogue.cost g t = 1 ↔ κ t = .gauge := by
  unfold OpenCatalogue.cost
  split
  · next h =>
    have hge : 2 ≤ (κ t).order := by
      cases hk : κ t <;> first | decide | exact False.elim (h hk)
    exact iff_of_false (by omega) h
  · next h => simp [not_not.mp h, QED.Wick.VertexKind.order]

private theorem slot_unique (hk : ∀ t, κ t ≠ .photonCt) (a b : QED.Wick.PhotonSlot κ)
    (h : a.1 = b.1) : a = b := by
  rcases a with ⟨i,k⟩
  rcases b with ⟨j,l⟩
  change i = j at h
  subst j
  have hn : (κ i).photonSlots ≤ 1 := by
    have hh := hk i
    cases he : κ i <;> first | decide | exact False.elim (hh he)
  have he : k = l := Fin.ext (by omega)
  rw [he]

private theorem across_slot (e : CatalogueEntry 1) (hk : ∀ t, e.kinds t ≠ .photonCt)
    (a : QED.Wick.PhotonSlot e.kinds) : crossesExternal e a.1 =
      Sum.elim (fun _ => false) (fun b => decide (externalPosition e < b.1.val)) (e.C.1.2 (.inr a))
          := by
  have hp : 0 < (e.kinds a.1).photonSlots := Nat.zero_lt_of_lt a.2.isLt
  rw [crossesExternal, dite_eq_left hp, slot_unique hk ⟨a.1,⟨0,hp⟩⟩ a rfl]

private theorem across_pos (e : CatalogueEntry 1) (t : Fin e.N) (ha : crossesExternal e t = true) :
    0 < (e.kinds t).photonSlots := by
  by_contra hn
  rw [crossesExternal, dite_eq_right hn] at ha
  contradiction

private theorem cross_match {K : ℕ} (hK : 0 < K) {R : RepC N} (hr : R ∈ OpenCatalogue.entries K N)
    (hk : ∀ t, R.kinds t ≠ .photonCt) {x : QED.Wick.PhotonSlot R.kinds}
    (hx : R.rep.1.2 (.inl 0) = .inr x) :
    crossingCount R.rep x.1 = crossingPhotons (toCatalogueEntry R) := by
  have ht (a : QED.Wick.PhotonSlot R.kinds) :
      (Sum.elim (fun _ => false)
        (fun s : QED.Wick.PhotonSlot R.kinds => decide (linePosition R.rep x.1 < linePosition R.rep
            s.1))
        (R.rep.1.2 (.inr a))) = crossesExternal (toCatalogueEntry R) a.1 := by
    have he := across_slot (toCatalogueEntry R) hk a
    rw [he, probe_eq hx]
    simp only [position_range hK hr]
    rfl
  rw [crossingCount, crossingPhotons, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange _).filter _)]
  apply Finset.card_bij (fun a _ => a.1)
  · intro a ha
    obtain ⟨ha₁,ha₂⟩ := (Finset.mem_filter.mp ha).2
    rw [ht] at ha₂
    rw [position_range hK hr, position_range hK hr] at ha₁
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩)
    rw [Bool.and_eq_true, decide_eq_true_eq, probe_eq hx]
    exact ⟨ha₁,ha₂⟩
  · intro a _ b _ hab
    exact slot_unique hk a b hab
  · intro t ht'
    simp only [List.mem_toFinset, List.mem_filter, probe_eq hx, Bool.and_eq_true,
      decide_eq_true_eq] at ht'
    have hp := across_pos (toCatalogueEntry R) t ht'.2.2
    refine ⟨⟨t,⟨0,hp⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,rfl⟩
    rw [ht, position_range hK hr, position_range hK hr]
    exact ht'.2

/-- The external vertex carries no counterterm and the sides have the given orders. -/
private def hasSides (z l r : ℕ) (e : CatalogueEntry 1) : Bool :=
  externalOrder e == 1 && sideData e == (z, 2*l+z, 2*r+z)

private theorem before_cost {K : ℕ} (hK : 0 < K) {R : RepC N} (hr : R ∈ OpenCatalogue.entries K N)
    {x : QED.Wick.PhotonSlot R.kinds} (hx : R.rep.1.2 (.inl 0) = .inr x) :
    orderOn R.rep R.grad (· < linePosition R.rep x.1) = orderBefore (toCatalogueEntry R) := by
  rw [order_as_sum, orderBefore, probe_eq hx]
  exact Finset.sum_congr rfl fun i _ => by rw [position_range hK hr, position_range hK hr]; rfl

private theorem after_cost {K : ℕ} (hK : 0 < K) {R : RepC N} (hr : R ∈ OpenCatalogue.entries K N)
    {x : QED.Wick.PhotonSlot R.kinds} (hx : R.rep.1.2 (.inl 0) = .inr x) :
    orderOn R.rep R.grad (linePosition R.rep x.1 < ·) = orderAfter (toCatalogueEntry R) := by
  rw [order_as_sum, orderAfter, probe_eq hx]
  exact Finset.sum_congr rfl fun i _ => by rw [position_range hK hr, position_range hK hr]; rfl

private theorem min_max (a b z l r : ℕ) (hlr : l ≤ r) :
    (min a b, max a b) = (2*l+z, 2*r+z) ↔
      (a = 2*l+z ∧ b = 2*r+z) ∨ (a = 2*r+z ∧ b = 2*l+z) := by
  rw [Prod.mk.injEq]
  omega

private theorem hasSides_iff (z l r : ℕ) (hlr : l ≤ r) {K : ℕ} (hK : 0 < K) {R : RepC N}
    (hr : R ∈ OpenCatalogue.entries K N) :
    hasSides z l r (toCatalogueEntry R) = true ↔ IsSides z l r R.rep R.grad := by
  have hn := OpenCatalogue.pos_N (OpenCatalogue.entry_props hK R hr).2.2.1 hK
  cases N with
  | zero => omega
  | succ n =>
    have h := OpenCatalogue.Routing.standard_of_entry hK R hr
    rw [hasSides, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, sideData, Prod.mk.injEq,
        min_max _ _ _ _ _ hlr]
    constructor
    · rintro ⟨hprobe,hcount,hs⟩
      rw [probe_cost h.at_x0, cost_one] at hprobe
      refine ⟨h.open_only,h.x0,h.at_x0,hprobe,?_,?_⟩
      · rw [cross_match hK hr h.hk h.at_x0, hcount]
      · rw [before_cost hK hr h.at_x0, after_cost hK hr h.at_x0]
        exact hs
    · rintro ⟨_,x,hx,hprobe,hcount,hs⟩
      rw [cross_match hK hr h.hk hx] at hcount
      rw [before_cost hK hr hx, after_cost hK hr hx] at hs
      rw [probe_cost hx, cost_one]
      exact ⟨hprobe,hcount,hs⟩

end

section

variable {N : ℕ} {κ : Fin N → QED.Wick.VertexKind}

private theorem weight (z l r : ℕ) [Fintype (Contraction 1 1 κ)]
    (g : Graded.Grading κ) (v : Contraction 1 1 κ → ℂ) :
    (∑ C with IsOnePI C ∧ IsSides z l r C g, ((fermionSign C : ℤ) : ℂ) * v C) =
      ∑ C with IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C,
        ((fermionSign C : ℤ) : ℂ) * (if IsSides z l r C g then v C else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases h : IsSides z l r C g
  · simp [h,h.1]
  · simp [h]

/-- The value of a contraction with its counterterms, at given momenta and indices. -/
private def contractionAt (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4)
    (C : Contraction 1 1 κ) (g : Graded.Grading κ) :=
  Graded.contractionValue P (electronFlavors P) D C g (fun _ => p') (fun _ => p)
    (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => μ)

/-- The value of a catalogue entry, at given momenta and indices. -/
private def entryAt (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4)
    (e : CatalogueEntry 1) := contractionAt P D p' p μ i j e.C e.g

/-- All vertex graphs of the order `K`. -/
private def vertexGraphs (K : ℕ) : List (CatalogueEntry 1) :=
  (List.range (K+1)).flatMap fun n => (OpenCatalogue.entries K n).map toCatalogueEntry

private theorem finite_select (K N z l r : ℕ) (hK : 0 < K) (hlr : l ≤ r)
    (P : Params) (D : Ct) (p' p : Momentum) (μ i j : Fin 4) :
    ((N.factorial : ℂ)⁻¹ *
      ∑ κ : Fin N → QED.Wick.VertexKind,
        ∑ g ∈ (Fintype.piFinset fun _ : Graded.CtVertex κ => Finset.range (K+1)).filter
          (fun g => Graded.gradedOrder κ g = K),
          ∑ C ∈ (Finset.univ : Finset (Contraction 1 1 κ)).filter
              (fun C => IsOnePI C ∧ IsSides z l r C g),
            ((fermionSign C : ℤ) : ℂ) * contractionAt P D p' p μ i j C g) =
    ((OpenCatalogue.entries K N).map fun R =>
      if hasSides z l r (toCatalogueEntry R) then entryAt P D p' p μ i j (toCatalogueEntry R) else
          0).sum := by
  have hmom : ∑ _ : Fin 1, p' = (∑ _ : Fin 1, p) + ∑ _ : Fin 1, (p' - p) := by simp
  have key := OpenCatalogue.signed_sum hK (N := N) (instF := fun _ => inferInstance)
    (instCF := fun _ => inferInstance) (instCE := fun _ => inferInstance)
    (instG := fun _ => inferInstance) (instC := fun _ => inferInstance)
    (fun C g => if IsSides z l r C g then contractionAt P D p' p μ i j C g else 0)
    (fun π hκ C g hC => by
      rw [show IsSides z l r (relabelK π hκ C) (gradMap π hκ g) = IsSides z l r C g from
        propext (sides_relabel_iff π hκ C g z l r)]
      unfold contractionAt
      rw [contractionValue_relabelK P (electronFlavors P) D π hκ hC g hmom])
  have hn : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos N).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hn]
  refine Eq.trans ?_ (key.trans (congrArg ((N.factorial : ℂ) * ·) ?_))
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun g _ => ?_
    · rfl
    · exact weight z l r g (fun C => contractionAt P D p' p μ i j C g)
  · rw [← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun t _ => ?_
    let R := (OpenCatalogue.entries K N).get t
    have hr : R ∈ OpenCatalogue.entries K N := List.get_mem _ _
    change (fermionSign R.rep : ℂ) *
      (if IsSides z l r R.rep R.grad then contractionAt P D p' p μ i j R.rep R.grad else 0) =
      if hasSides z l r (toCatalogueEntry R) then entryAt P D p' p μ i j (toCatalogueEntry R) else 0
    simp only [OpenCatalogue.entry_sign hK R hr, hasSides_iff z l r hlr hK hr,
      Int.cast_one, one_mul]
    rfl

private theorem sum_filter (L : List (CatalogueEntry 1)) (test : CatalogueEntry 1 → Bool) (f :
    CatalogueEntry 1 → ℂ) :
    ((L.filter test).map f).sum = (L.map fun e => if test e then f e else 0).sum := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    cases h : test e <;> simp [h, ih]

private theorem sum_vertexGraphs (K : ℕ) (f : CatalogueEntry 1 → ℂ) :
    ((vertexGraphs K).map f).sum = ∑ N ∈ Finset.range (K+1),
      ((OpenCatalogue.entries K N).map fun R => f (toCatalogueEntry R)).sum := by
  rw [vertexGraphs, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Function.comp_def, List.map_map]

/-- **The vertex of the graphs with given sides is the sum over the entries of the catalogue with
these sides.** -/
private theorem familyVertex_eq_sum (K z l r : ℕ) (hK : 0 < K) (hlr : l ≤ r) (P : Params) (D : Ct)
    (p' p : Momentum) (μ i j : Fin 4) :
    Graded.familyVertex P (electronFlavors P) D (fun C g => IsOnePI C ∧ IsSides z l r C g)
        K p' p μ i j = (1 / Complex.I) *
      (((vertexGraphs K).filter (hasSides z l r)).map (entryAt P D p' p μ i j)).sum := by
  rw [Graded.familyVertex, Matrix.of_apply, Graded.selectedPart, sum_filter, sum_vertexGraphs]
  apply congrArg ((1/Complex.I) * ·)
  refine Finset.sum_congr rfl fun n _ => ?_
  convert finite_select K n z l r hK hlr P D p' p μ i j
  rfl

private theorem sum_at (L : List (CatalogueEntry 1)) (P : Params) (D : Ct) (ε : ℝ)
    (p' p : Momentum) (μ i j : Fin 4) :
    (L.map (entryVertex P D)).sum ε p' p μ i j = (1/Complex.I) *
      (L.map (entryAt {P with ε} D p' p μ i j)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add]
    change entryVertex P D e ε p' p μ i j + (L.map (entryVertex P D)).sum ε p' p μ i j = _
    rw [ih]
    rfl

private theorem setThreeVertex_eq (P : Params) (D : Ct) : setThreeVertex P D = setVertex 2 P D := by
  funext ε p' p μ
  ext i j
  rw [setThreeVertex, setVertex, sum_at]
  exact familyVertex_eq_sum 9 1 1 2 (by decide) (by decide) {P with ε} D p' p μ i j

private theorem setThreeSum : SetThreeSum := fun P D _ => setThreeVertex_eq P D

end

section

variable {N : ℕ} {κ κ' : Fin N → QED.Wick.VertexKind} {C : Contraction 1 1 κ}

private theorem walk_back (hk : ∀ t, κ t ≠ .photonCt) (hs : OpenCatalogue.Std C)
    (m : ℕ) (hm : m ≤ N) :
    (seWalk (ccC C) m (fvt ((ccC C).1.1 (toFN κ m)))).map Fin.val = (List.range m).reverse := by
  induction m with
  | zero =>
    have he : (ccC C).1.1 (toFN κ 0) = .inl 0 := by
      rw [ccC_apply_eq_iff, hs, OpenCatalogue.first]
    rw [he]
    rfl
  | succ m ih =>
    let i : Fin N := ⟨m,hm⟩
    have he : (ccC C).1.1 (toFN κ (m+1)) = .inr ⟨i,hk i⟩ := by
      rw [ccC_apply_eq_iff, hs, OpenCatalogue.next]
    have hf : fstep (ccC C) i = fvt ((ccC C).1.1 (toFN κ m)) := by
      rw [fstep, dite_eq_right (hk i), OpenCatalogue.node hk hm]
    rw [he, seWalk]
    change (([i] ++ seWalk (ccC C) m ([i].flatMap (fstep (ccC C)))).map Fin.val) = _
    rw [List.flatMap_singleton, hf, List.map_append, ih (by omega), List.range_succ,
        List.reverse_append]
    rfl

private theorem range_back {K : ℕ} (hK : 0 < K) {R : RepC N}
    (hr : R ∈ OpenCatalogue.entries K N) : seLine (ccC R.rep) = (List.finRange N).reverse := by
  have hn := OpenCatalogue.pos_N (OpenCatalogue.entry_props hK R hr).2.2.1 hK
  cases N with
  | zero => omega
  | succ n =>
    have h := OpenCatalogue.Routing.standard_of_entry hK R hr
    have hw := walk_back h.hk h.std (n+1) le_rfl
    rw [show toFN R.kinds (n+1) = .inl 0 by simp [toFN]] at hw
    apply List.map_injective_iff.mpr (Fin.val_injective (n := n+1))
    rw [seLine, hw, ← line_range hK hr, List.map_reverse,
      (OpenCatalogue.entry_props hK R hr).2.2.2.2, List.range_eq_range']

private theorem position_back {K : ℕ} (hK : 0 < K) {R : RepC N}
    (hr : R ∈ OpenCatalogue.entries K N) (i : Fin N) :
    linePosition (ccC R.rep) i = i.rev.val := by
  rw [linePosition, range_back hK hr, List.finRange_reverse]
  have h := idxOf_map_perm Fin.revPerm (List.finRange N) i.rev
  rw [List.idxOf_finRange] at h
  change (List.map Fin.rev _).idxOf i.rev.rev = _ at h
  rwa [Fin.rev_rev] at h

private theorem cc_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 1 κ) :
    ccC (relabelK π hκ C) = relabelK π hκ (ccC C) := by
  apply Subtype.ext
  rfl

private theorem position_flip (hi : IsOnePI C) (ho : ThreeLoop.IsOpenLineOnly C) (a b : Fin N) :
    linePosition (ccC C) a < linePosition (ccC C) b ↔ linePosition C b < linePosition C a := by
  have hk : 0 < Graded.gradedOrder κ 0 := by
    rw [← OpenCatalogue.sum_cost]
    exact (OpenCatalogue.positive 0 a).trans_le
      (Finset.single_le_sum (f := OpenCatalogue.cost (κ := κ) 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  obtain ⟨R, hr, π, hκ, rfl, _⟩ := OpenCatalogue.complete hk 0 rfl hi ho
  obtain ⟨a,rfl⟩ := π.surjective a
  obtain ⟨b,rfl⟩ := π.surjective b
  rw [cc_relabel, position_relabel, position_relabel, position_relabel, position_relabel,
    position_back hk hr, position_back hk hr, position_range hk hr, position_range hk hr]
  exact Fin.rev_lt_rev

/-- The photon end at the other end of the line. -/
private def mate (C : Contraction 1 1 κ) (s : QED.Wick.PhotonSlot κ) : QED.Wick.PhotonSlot κ :=
  Sum.elim (fun _ => s) id (C.1.2 (.inr s))

/-- The photon lines over a vertex. -/
private def passing (C : Contraction 1 1 κ) (t : Fin N) :=
  Finset.univ.filter fun s : QED.Wick.PhotonSlot κ =>
    linePosition C s.1 < linePosition C t ∧
    Sum.elim (fun _ => false) (fun s' => decide (linePosition C t < linePosition C s'.1))
      (C.1.2 (.inr s)) = true

private theorem passing_iff (t : Fin N) (s : QED.Wick.PhotonSlot κ) :
    s ∈ passing C t ↔ linePosition C s.1 < linePosition C t ∧
    ∃ a : QED.Wick.PhotonSlot κ, C.1.2 (.inr s) = .inr a ∧ linePosition C t < linePosition C a.1 :=
        by
  unfold passing
  cases h : C.1.2 (.inr s) <;> simp [h]

private theorem mate_swap (hi : IsOnePI C) (ho : ThreeLoop.IsOpenLineOnly C)
    (t : Fin N) (s : QED.Wick.PhotonSlot κ) (hs : s ∈ passing C t) :
    mate C s ∈ passing (ccC C) t ∧ mate C (mate C s) = s := by
  obtain ⟨hl,a,ha,hr⟩ := (passing_iff _ _).mp hs
  have he : C.1.2 (.inr a) = .inr s := by
    have h := (C.2 (.inr s)).1
    rwa [ha] at h
  have hm : mate C s = a := by rw [mate, ha]; rfl
  rw [hm]
  refine ⟨(passing_iff _ _).mpr ⟨(position_flip hi ho _ _).mpr hr,s,he,
    (position_flip hi ho _ _).mpr hl⟩,?_⟩
  rw [mate, he]
  rfl

private theorem crossing_le_flip (hi : IsOnePI C) (ho : ThreeLoop.IsOpenLineOnly C)
    (t : Fin N) : crossingCount C t ≤ crossingCount (ccC C) t := by
  change (passing C t).card ≤ (passing (ccC C) t).card
  refine Finset.card_le_card_of_injOn (mate C) (fun a ha => (mate_swap hi ho t a ha).1) ?_
  intro a ha b hb he
  exact (mate_swap hi ho t a ha).2.symm.trans
    ((congrArg (mate C) he).trans (mate_swap hi ho t b hb).2)

private theorem crossing_flip (hi : IsOnePI C) (ho : ThreeLoop.IsOpenLineOnly C) (t : Fin N) :
    crossingCount (ccC C) t = crossingCount C t := by
  refine Nat.le_antisymm ?_ (crossing_le_flip hi ho t)
  simpa only [ccC_ccC] using crossing_le_flip (isOnePI_ccC hi) (SetEMirror.isOpenLineOnly_ccC ho) t

/-- Charge conjugation keeps the orders of the two sides. -/
private theorem isSides_conj {z l r : ℕ} {g : Graded.Grading κ} (hi : IsOnePI C)
    (h : IsSides z l r C g) : IsSides z l r (ccC C) g := by
  obtain ⟨ho,x,hx,hk,hc,hs⟩ := h
  refine ⟨SetEMirror.isOpenLineOnly_ccC ho,x,hx,hk,(crossing_flip hi ho _).trans hc,?_⟩
  have he : orderOn (ccC C) g (· < linePosition (ccC C) x.1) =
      orderOn C g (linePosition C x.1 < ·) := by
    simp only [order_as_sum, position_flip hi ho]
  have he' : orderOn (ccC C) g (linePosition (ccC C) x.1 < ·) =
      orderOn C g (· < linePosition C x.1) := by
    simp only [order_as_sum, position_flip hi ho]
  rw [he, he']
  exact hs.symm.imp And.symm And.symm

private theorem setThreeMirror : SetThreeMirror := by
  intro P D _ p' p _ V W hv hw μ
  exact chargeConj_lim_eq_of_eventually (hv μ) (hw μ) (.of_forall fun ε =>
    chargeConj_familyVertex {P with ε} (electronFlavors P) D
      (fun C g => IsOnePI C ∧ IsSides 1 1 2 C g)
      (fun _ _ h => ⟨isOnePI_ccC h.1, isSides_conj h.1 h.2⟩)
      (fun _ _ h => h.1) 9 p' p μ)

end

private theorem large {n : ℕ} {R : RepC n} (hR : R ∈ OpenCatalogue.entries 9 n)
    (hc : externalOrder ⟨n,R.kinds,R.rep,R.grad⟩ = 1) : 1 < n := by
  have ho := (OpenCatalogue.entry_props (by decide) R hR).2.2.1
  have hn := OpenCatalogue.pos_N ho (by decide)
  by_contra h
  obtain rfl : n = 1 := by omega
  rw [← OpenCatalogue.sum_cost, Fin.sum_univ_one] at ho
  rw [externalOrder, Fin.sum_univ_one] at hc
  split at hc
  · exact (by decide : (9 : ℕ) ≠ 1) (ho.symm.trans hc)
  · contradiction

private theorem smooth_entry {P : Params} (hp : Physical P) (D : Ct)
    {n : ℕ} (hn : 0 < n) {R : RepC (n+1)} (hR : R ∈ OpenCatalogue.entries 9 (n+1)) :
    Regular P.m (entryVertex P D ⟨n+1,R.kinds,R.rep,R.grad⟩) := by
  change Regular P.m (fun ε => (1 / Complex.I) • onEntry P (flavors P) D R.rep R.grad ε)
  apply Regular.smul
  let h := standard_of_entry (by decide : 0 < 9) R hR
  obtain ⟨tag,ht⟩ := h.numbering_exists h.numbering (h.loop_pos hn)
  let O := h.layout h.numbering ht
  let Q := Index.physical P (flavors P)
  rw [h.motion P (flavors P) D h.numbering O R.grad]
  have hΛ := hp.toRegulated.hΛ
  have hb := tilt_safe Q hp.hm hp.hγ hΛ (loopCount R.rep)
  exact ⟨Shell.cov O Q _ _ _ h rfl (h.loop_pos hn) hp.hm (h.route O) hb,
    Shell.smooth O Q _ _ _ h rfl (h.loop_pos hn) (h.route O) hb⟩

private theorem regular_selected {P : Params} (hp : Physical P) (D : Ct)
    {e : CatalogueEntry 1} (he : e ∈ vertexCatalogue 4) (hc : externalOrder e = 1) :
    Regular P.m (entryVertex P D e) := by
  obtain ⟨n, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨R,hR,rfl⟩ := List.mem_map.mp he
  have hn := large hR hc
  cases n with
  | zero => omega
  | succ n => exact smooth_entry hp D (by omega) hR

private theorem regular_sum {m : ℝ} (hm : 0 < m)
    (L : List (CatalogueEntry 1)) (f : CatalogueEntry 1 → ℝ → QED.ChainProof.SetEFixed.VertexFun)
    (h : ∀ e ∈ L, Regular m (f e)) : Regular m ((L.map f).sum) := by
  have he : (L.map f).sum = fun ε => ∑ i : Fin L.length, f (L.get i) ε := by
    rw [show L.map f = List.ofFn (f ∘ L.get) by rw [← List.map_ofFn, List.ofFn_get],
      List.sum_ofFn]
    funext ε
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Regular.sum (Z := fun i => f (L.get i)) hm fun i => h _ (List.get_mem _ i)

/-- The vertex of the graphs of a set is regular near the shell. -/
private theorem regular_setVertex (s : SetIndex) {P : Params} (hp : Physical P) (D : Ct) :
    Regular P.m (setVertex s P D) := by
  refine regular_sum hp.hm _ _ fun e he => ?_
  obtain ⟨hm,hc⟩ := List.mem_filter.mp he
  exact regular_selected hp D hm (eq_of_beq (Bool.and_eq_true _ _ |>.mp hc).1)

private theorem setVertexRegular : SetVertexRegular := fun _ D hp => regular_setVertex 2 hp D

/-- **The link of set 3**: at fixed regulators the graphs of set 3, with their counterterms, have
the magnetic moment that is given by the regulated integral. -/
theorem isSetThreeLink : GroupV.IsSetThreeLink := by
  intro P D s hp hd hs r h
  let E := ThreeLoop.noLoopRemainder D s
  have hB := setThreeMatches.2.2.2 P E hp (lowerConditions P D s hp hd hs)
  obtain ⟨Y, hY⟩ := hB.2.1
  obtain ⟨hsoft, hreg⟩ := hB.2.2 Y hY
  rw [regulatedValue_eq_of_agreesOnSet Word.reference_agreesOnSet_wickWords,
      ← momentUnit_sum] at hreg
  have hmir := setThreeMirror P E hp
  rw [setThreeSum P E hp] at hmir
  obtain ⟨Q, hQ, hQ'⟩ := isCloseTo_of_soft hp (setVertexRegular P E hp) hmir hsoft h
  refine ⟨Q, hQ, fun p' p hpp => ?_⟩
  change (∃ V, IsSetThreeVertexLimit P E p' p V) ∧ ∀ V, IsSetThreeVertexLimit P E p' p V →
    test P p' p V (fun z => ‖z - regulatedValue Reference.values 2 P.m (P.mγ, P.Λ)‖ < r)
  simp only [isSetThreeVertexLimit_iff, setThreeSum P E hp, hreg]
  exact hQ' p' p hpp

end

end QED.FourLoop.GroupV.Link
