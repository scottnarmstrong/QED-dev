/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.TotalProof.LeptonCComb
public import QED.ChainProof.SetCLinkClassMain
public import QED.ChainProof.SetCLinkShareTree

import QED.ChainProof.SetCLinkSum
import QED.ChainProof.SetESplitEnum

/-!
# Set (c) and the vacuum-polarization share contain one element

The contractions of set (c) at order `7` (`combClass_setC`), and those that fix the
vacuum-polarization share of the level-one counterterms, i.e. the selections `selSE` at order `4`
(`combClass_selSE`) and `selV` at order `5` (`combClass_selV`), belong to the class `CombClass` of
the contractions that are linear in one vacuum-polarization element.
-/

@[expose] public section

open QED.WickModel (Contraction IsOnePI)
open QED.Graded
open QED.Lepton.Proof.HM (IsSimple HasLoop OnOpen)
open QED.TwoLoop.Relabel (relabelK extFK fvMap)
open QED.ChainProof.SetCLink (repsC RepC)

namespace QED.TotalProof.LeptonC

variable {nA N : ℕ} {κ : Fin N → Wick.VertexKind}

/-- The vertex `t` is a fermion vertex on the open line. -/
def OnLine (C : Contraction 1 nA κ) (t : Fin N) : Prop :=
  ∃ v : Wick.FermionVertex κ, v.1 = t ∧ (C.1.1).SameCycle (.inl 0) (.inr v)

theorem OnLine.onOpen {C : Contraction 1 nA κ} {v : Wick.FermionVertex κ} (h : OnLine C v.1) :
    OnOpen C v := by
  obtain ⟨v', e, hv⟩ := h
  obtain rfl : v' = v := Subtype.ext e
  exact ⟨0, hv.symm⟩

theorem OnLine.ne_photonCt {C : Contraction 1 nA κ} {t : Fin N} (h : OnLine C t) :
    κ t ≠ .photonCt := by
  obtain ⟨v, rfl, -⟩ := h
  exact v.2

/-! ### The three kinds of element -/

/-- **A bubble** and otherwise the open line. -/
theorem combClass_of_bubble {C : Contraction 1 nA κ} {g : Grading κ} (hg : ∀ t, g t = 0)
    {u w : Wick.FermionVertex κ} (ku : κ u.1 = .gauge) (kw : κ w.1 = .gauge)
    (su : C.1.1 (.inr u) = .inr w) (sw : C.1.1 (.inr w) = .inr u)
    (h : ∀ t : Fin N, t = u.1 ∨ t = w.1 ∨ OnLine C t) : CombClass C g := by
  have hcase : ∀ t : Wick.FermionVertex κ, ¬ OnOpen C t → t = u ∨ t = w := fun t ht => by
    rcases h t.1 with e | e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)
    · exact absurd e.onOpen ht
  have huw : (C.1.1).SameCycle (.inr u) (.inr w) := ⟨1, by rw [zpow_one, su]⟩
  refine ⟨⟨fun t ht => ?_, fun t s ht hs => ?_⟩, Or.inl ⟨⟨u, ?_⟩, hg, fun t => ?_⟩⟩
  · rcases hcase t ht with rfl | rfl
    · exact ku
    · exact kw
  · rcases hcase t ht with rfl | rfl <;> rcases hcase s hs with rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact huw
    · exact huw.symm
    · exact Equiv.Perm.SameCycle.refl _ _
  · rintro ⟨i, hi⟩
    have := ChainProof.SetALink.mem_of_sameCycle_of_mapsTo (T := {Sum.inr u, Sum.inr w})
      (by simp [su, sw]) (by simp) hi
    simp at this
  · rcases h t with rfl | rfl | h
    · rw [ku]; exact fun h => Wick.VertexKind.noConfusion h
    · rw [kw]; exact fun h => Wick.VertexKind.noConfusion h
    · exact h.ne_photonCt

/-- **A `δ₃` vertex** and otherwise the open line. -/
theorem combClass_of_photonCt {C : Contraction 1 nA κ} {g : Grading κ} (hg : ∀ t, g t = 0)
    {t₀ : Fin N} (k₀ : κ t₀ = .photonCt) (h : ∀ t : Fin N, t = t₀ ∨ OnLine C t) :
    CombClass C g := by
  have hall : ∀ t : Wick.FermionVertex κ, OnOpen C t := fun t => by
    rcases h t.1 with e | e
    · exact absurd (e ▸ k₀) t.2
    · exact e.onOpen
  refine ⟨⟨fun t ht => absurd (hall t) ht, fun t s ht => absurd (hall t) ht⟩,
    Or.inr (Or.inl ⟨fun ⟨t, ht⟩ => ht (hall t), hg, t₀, k₀, fun t ht => ?_⟩)⟩
  exact (h t).resolve_right fun e => e.ne_photonCt ht

/-- **One level-`1` counterterm** and otherwise gauge vertices, all on the open line. -/
theorem combClass_of_levelOne {C : Contraction 1 nA κ} {g : Grading κ} {t₀ : CtVertex κ}
    (h : ∀ t : Fin N, OnLine C t) (h₀ : g t₀ = 1) (hu : ∀ t : CtVertex κ, t = t₀) :
    CombClass C g := by
  have hall : ∀ t : Wick.FermionVertex κ, OnOpen C t := fun t => (h t.1).onOpen
  refine ⟨⟨fun t ht => absurd (hall t) ht, fun t s ht => absurd (hall t) ht⟩,
    Or.inr (Or.inr ⟨fun ⟨t, ht⟩ => ht (hall t), fun t => hu t ▸ h₀, t₀.1, t₀.2,
      (h t₀.1).ne_photonCt, fun t ht => congrArg Subtype.val (hu ⟨t, ht⟩)⟩)⟩

/-! ### Set (c) -/

/-- The level-`1` representatives have every field on the open line and no `photonCt` vertex. -/
theorem repsCS_open : ∀ R ∈ ChainProof.SetCLink.repsCS N, (∀ t, R.kinds t ≠ .photonCt) ∧
    ∀ x, (R.rep.1.1).SameCycle (.inl 0) x := by
  match N with
  | 0 | 1 | 2 => intro R hR; exact absurd hR (by simp [ChainProof.SetCLink.repsCS])
  | 3 =>
    simp only [ChainProof.SetCLink.repsCS, List.mem_cons, List.not_mem_nil, or_false]
    rintro R (rfl | rfl | rfl) <;> decide +kernel
  | 4 =>
    simp only [ChainProof.SetCLink.repsCS, List.mem_cons, List.not_mem_nil, or_false]
    rintro R (rfl | rfl) <;> decide +kernel
  | _ + 5 => intro R hR; exact absurd hR (by simp [ChainProof.SetCLink.repsCS])

theorem repsCZ_grad : ∀ R ∈ ChainProof.SetCLink.repsCZ N, R.grad = 0 := by
  match N with
  | 0 | 1 | 2 | 3 => intro R hR; exact absurd hR (by simp [ChainProof.SetCLink.repsCZ])
  | 4 =>
    simp only [ChainProof.SetCLink.repsCZ, List.mem_cons, List.not_mem_nil, or_false]
    rintro R (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
  | 5 =>
    simp only [ChainProof.SetCLink.repsCZ, List.mem_cons, List.not_mem_nil, or_false]
    rintro R (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
  | 6 =>
    simp only [ChainProof.SetCLink.repsCZ, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro R (⟨i, -, rfl | rfl⟩ | rfl | rfl) <;> rfl
  | 7 =>
    simp only [ChainProof.SetCLink.repsCZ, List.mem_map]
    rintro R ⟨i, -, rfl⟩
    rfl
  | _ + 8 => intro R hR; exact absurd hR (by simp [ChainProof.SetCLink.repsCZ])

/-- **A set (c) contraction of order `7` has level `0`, or only the open line.** -/
theorem level_setC {C : Contraction 1 1 κ} {g : Grading κ} (hg : gradedOrder κ g = 7)
    (h1 : IsOnePI C) (hC : ThreeLoop.IsSetC C g) :
    (∀ t, g t = 0) ∨ ((∀ t, κ t ≠ .photonCt) ∧ ∀ x, (C.1.1).SameCycle (.inl 0) x) := by
  obtain ⟨R, hR, π, hκ, rfl, rfl⟩ := ChainProof.SetCLink.exists_rep_setC g hg h1 hC
  rcases List.mem_append.1 hR with h | h
  · left
    rw [repsCZ_grad R h]
    exact fun _ => rfl
  · right
    obtain ⟨hk, hs⟩ := repsCS_open R h
    refine ⟨fun t => ?_, fun x => ?_⟩
    · have := hk (π.symm t)
      rwa [← hκ, Equiv.apply_symm_apply] at this
    · obtain ⟨y, rfl⟩ := (extFK (nf := 1) π hκ).surjective x
      exact (ChainProof.SetESplit.sameCycle_relabelK π hκ R.rep (.inl 0) y).2 (hs y)

/-- **The set (c) contractions of order `7` contain one element.** -/
theorem combClass_setC {C : Contraction 1 1 κ} {g : Grading κ} (hg : gradedOrder κ g = 7)
    (h1 : IsOnePI C) (hC : ThreeLoop.IsSetC C g) : CombClass C g := by
  have hl := level_setC hg h1 hC
  obtain ⟨-, ⟨t₀, k₀, h⟩ | ⟨u, w, ku, kw, -, su, sw, h⟩ | ⟨h, t₀, h₀, hu⟩⟩ := hC
  · refine combClass_of_photonCt (hl.resolve_right fun h' => h'.1 t₀ k₀) k₀ h
  · refine combClass_of_bubble (hl.resolve_right fun h' => ?_) ku kw su sw h
    exact ChainProof.SetCLink.not_sameCycle_bubble su sw (h'.2 _)
  · exact combClass_of_levelOne h h₀ hu

/-! ### The selections of the vacuum-polarization share -/

theorem onLine_of_apply {C : Contraction 1 nA κ} {v : Wick.FermionVertex κ}
    (h : (C.1.1).SameCycle (.inl 0) (.inr v)) : OnLine C v.1 := ⟨v, rfl, h⟩

theorem sameCycle_step {C : Contraction 1 nA κ} {x y z : Fin 1 ⊕ Wick.FermionVertex κ}
    (h : (C.1.1).SameCycle x y) (e : C.1.1 y = z) : (C.1.1).SameCycle x z :=
  h.trans ⟨1, by rw [zpow_one, e]⟩

theorem combClass_of_isVPSelfEnergy {C : Contraction 1 0 κ} (h : ThreeLoop.IsVPSelfEnergy C) :
    CombClass C 0 := by
  obtain ⟨a, c, sa, sc, x, y, -, -, h0, h1, -, -, -, -, -, hr⟩ := h
  have ha := sameCycle_step (Equiv.Perm.SameCycle.refl _ _) h0
  have hc := sameCycle_step ha h1
  rcases hr with ⟨kx, -, -, hex⟩ | ⟨kx, ky, -, ⟨u, w, hu, hw, huw, hwu⟩, hex⟩
  · refine combClass_of_photonCt (fun _ => rfl) kx fun t => ?_
    rcases hex t with rfl | rfl | rfl
    · exact Or.inr (onLine_of_apply ha)
    · exact Or.inr (onLine_of_apply hc)
    · exact Or.inl rfl
  · refine combClass_of_bubble (fun _ => rfl) (hu ▸ kx) (hw ▸ ky) huw hwu fun t => ?_
    rcases hex t with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (onLine_of_apply ha))
    · exact Or.inr (Or.inr (onLine_of_apply hc))
    · exact Or.inl hu.symm
    · exact Or.inr (Or.inl hw.symm)

theorem combClass_of_isVPChain {C : Contraction 1 1 κ} (h : VPChain.IsVPChain 1 C) :
    CombClass C 0 := by
  obtain ⟨a, b, c, sb, src, dst, -, -, -, h0, h1, h2, -, -, -, -, -, -, hr, hex⟩ := h
  have ha := sameCycle_step (Equiv.Perm.SameCycle.refl _ _) h0
  have hb := sameCycle_step ha h1
  have hc := sameCycle_step hb h2
  rcases hr 0 with ⟨kx, ky, -, u, w, hu, hw, huw, hwu⟩ | ⟨kx, e, -⟩
  · refine combClass_of_bubble (fun _ => rfl) (hu ▸ kx) (hw ▸ ky) huw hwu fun t => ?_
    rcases hex t with rfl | rfl | rfl | ⟨i, hi⟩
    · exact Or.inr (Or.inr (onLine_of_apply ha))
    · exact Or.inr (Or.inr (onLine_of_apply hb))
    · exact Or.inr (Or.inr (onLine_of_apply hc))
    · obtain rfl := Subsingleton.elim i 0
      rcases hi with rfl | rfl
      · exact Or.inl hu.symm
      · exact Or.inr (Or.inl hw.symm)
  · refine combClass_of_photonCt (fun _ => rfl) kx fun t => ?_
    rcases hex t with rfl | rfl | rfl | ⟨i, hi⟩
    · exact Or.inr (onLine_of_apply ha)
    · exact Or.inr (onLine_of_apply hb)
    · exact Or.inr (onLine_of_apply hc)
    · obtain rfl := Subsingleton.elim i 0
      rcases hi with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl e

/-- A single vertex of a 1PI contraction with one external fermion pair, a counterterm of
level `1` with fermion fields, is in the class. -/
theorem combClass_one {κ : Fin 1 → Wick.VertexKind} {C : Contraction 1 nA κ} {g : Grading κ}
    (hk : κ 0 ≠ .gauge) (hk' : κ 0 ≠ .photonCt) (hg : ∀ t, g t = 1) (h1 : IsOnePI C) :
    CombClass C g := by
  have hsub : ∀ t : Fin 1, t = 0 := fun t => Subsingleton.elim t 0
  refine combClass_of_levelOne (t₀ := ⟨0, hk⟩) (fun t => ?_) (hg _)
    fun t => Subtype.ext (Subsingleton.elim _ _)
  obtain rfl := hsub t
  refine onLine_of_apply (v := ⟨0, hk'⟩) ⟨1, ?_⟩
  rw [zpow_one]
  have hne := h1.1.1 0 0
  rcases h : C.1.1 (.inl 0) with i | v
  · obtain rfl := Subsingleton.elim i 0
    exact absurd h hne
  · exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))

/-- **The self-energy selection at order `4`.** -/
theorem combClass_selSE {C : Contraction 1 0 κ} {g : Grading κ} (hg : gradedOrder κ g = 4)
    (h : ChainProof.SetCLink.selSE C g) : CombClass C g := by
  obtain ⟨h1, h⟩ := h
  by_cases hg0 : g = 0
  · subst hg0
    rcases h with h | h
    · exact combClass_of_isVPSelfEnergy h
    · rw [GradedProof.gradedOrder_zero] at hg
      obtain ⟨t, ht⟩ := GradedProof.SE2.forall_of_order_four
        (Q := fun {_ κ} _ => ∃ t, κ t = .gauge) (fun _ _ => ⟨0, rfl⟩) (fun _ _ => ⟨1, rfl⟩)
        (fun _ _ => ⟨0, rfl⟩) (fun _ _ => ⟨0, rfl⟩) (fun _ _ => ⟨1, rfl⟩) (fun _ _ => ⟨0, rfl⟩)
        (fun _ _ => ⟨0, rfl⟩) (fun _ _ => ⟨1, rfl⟩) (fun _ _ => ⟨0, rfl⟩) hg C h1
      exact absurd ht (h t)
  · obtain rfl := GradedProof.GEx2.eq_one_of_grading_ne_zero_se hg0 hg
    have hk := ChainProof.SetCLink.noGauge_of_grading_ne_zero_se hg0 hg C h1 0
    obtain ⟨k0, rfl⟩ : ∃ k0, κ = QED.WickModel.oneVertex k0 :=
      ⟨κ 0, QED.WickModel.eq_oneVertex κ⟩
    by_cases hf : k0 = .fermionCt
    · subst hf
      refine combClass_one hk (fun h => Wick.VertexKind.noConfusion h) (fun t => ?_) h1
      have : Subsingleton (CtVertex (QED.WickModel.oneVertex .fermionCt)) :=
        ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
      unfold gradedOrder at hg
      rw [Fintype.sum_subsingleton _ (0 : Fin 1), Fintype.sum_subsingleton _ t] at hg
      change 2 + _ = 4 at hg
      omega
    · exact absurd h1 (QED.WickModel.not_isOnePI_oneVertex_selfEnergy hf C)

/-- A 1PI vertex contraction of total order `5` has a gauge vertex. -/
theorem exists_gauge_of_order_five (h5 : ∑ t, (κ t).order = 5) {C : Contraction 1 1 κ}
    (h1 : IsOnePI C) : ∃ t, κ t = .gauge := by
  open QED.TwoLoop.Enumeration in
  by_contra hne
  push Not at hne
  have h2 : ∀ t, 2 ≤ (κ t).order := fun t => by
    have := hne t
    rcases hk : κ t <;> simp_all [Wick.VertexKind.order]
  have hN : N * 2 ≤ 5 := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun t => (κ t).order) 2 fun t _ => h2 t
    simpa [h5] using this
  obtain _ | _ | _ | N := N
  · simp at h5
  · rcases hk : κ 0 <;> simp [hk, Wick.VertexKind.order] at h5
  · have hmem : κ ∈ (Finset.univ : Finset (Fin 2 → Wick.VertexKind)).filter
        (fun κ => ∑ t, (κ t).order = 5) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩
    rw [filter_order_eq_five_two] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact absurd ((isOnePI_iff_Cf C).1 h1) (by simp [onePI_Cf])
    · exact absurd ((isOnePI_iff_Cp C).1 h1) (by simp [onePI_Cp])
    · exact absurd ((isOnePI_iff_fC C).1 h1) (by simp [onePI_fC])
    · exact absurd ((isOnePI_iff_pC C).1 h1) (by simp [onePI_pC])
  · omega

/-- **The vertex selection at order `5`.** -/
theorem combClass_selV {C : Contraction 1 1 κ} {g : Grading κ} (hg : gradedOrder κ g = 5)
    (h : ChainProof.SetCLink.selV C g) : CombClass C g := by
  obtain ⟨h1, h⟩ := h
  by_cases hg0 : g = 0
  · subst hg0
    rcases h with h | h
    · exact combClass_of_isVPChain h
    · rw [GradedProof.gradedOrder_zero] at hg
      obtain ⟨t, ht⟩ := exists_gauge_of_order_five hg h1
      exact absurd ht (h t)
  · obtain rfl := GradedProof.eq_one_of_level hg0 hg C h1
    obtain rfl := GradedProof.eq_gaugeCt_of_level hg0 hg
    refine combClass_one (fun h => Wick.VertexKind.noConfusion h)
      (fun h => Wick.VertexKind.noConfusion h) (fun t => ?_) h1
    rw [GradedProof.grading_eq_one hg]

end QED.TotalProof.LeptonC

end
