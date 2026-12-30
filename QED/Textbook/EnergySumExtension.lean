/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.EnergyMain
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Holomorphic extension of the finite graph sums
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Set
open QED.WickModel QED.Graded QED.FourLoop QED.OrderNine
open QED.PowerCounting QED.TwoLoop QED.TwoLoop.Routing
open QED.GradedProof.X0 QED.TwoLoop.Relabel
open QED.ChainProof.RepsIntBB QED.ChainProof.SetALinkV
open QED.LeptonFamilies
open scoped Classical Matrix

namespace QED.GradedProof.Bridge

noncomputable section

variable {P : Params} {nf na : ℕ}

private def Extension (f : ExternalMomenta ℝ nf na → ℂ) : Prop :=
  ∃ U : Set (ExternalMomenta ℂ nf na), ∃ W : ExternalMomenta ℂ nf na → ℂ,
    IsOpen U ∧ (∀ z ∈ U, DifferentiableAt ℂ W z) ∧
      ∀ p ∈ momentumRegion P nf na, complexMomenta p ∈ U ∧ W (complexMomenta p) = f p

private theorem Extension.congr {f g : ExternalMomenta ℝ nf na → ℂ}
    (h : Extension (P := P) f) (he : ∀ p ∈ momentumRegion P nf na, g p = f p) :
    Extension (P := P) g := by
  obtain ⟨U,W,hU,hd,hW⟩ := h
  exact ⟨U,W,hU,hd,fun p hp => ⟨(hW p hp).1, (hW p hp).2.trans (he p hp).symm⟩⟩

private theorem Extension.scale {f : ExternalMomenta ℝ nf na → ℂ}
    (h : Extension (P := P) f) (c : ℂ) : Extension (P := P) (fun p => c * f p) := by
  obtain ⟨U,W,hU,hd,hW⟩ := h
  exact ⟨U,fun z => c * W z,hU,fun z hz => (hd z hz).const_mul c,
    fun p hp => ⟨(hW p hp).1, congrArg (c * ·) (hW p hp).2⟩⟩

private theorem Extension.add {f g : ExternalMomenta ℝ nf na → ℂ}
    (h : Extension (P := P) f) (h' : Extension (P := P) g) :
    Extension (P := P) (fun p => f p + g p) := by
  obtain ⟨U,W,hU,hd,hW⟩ := h
  obtain ⟨U',W',hU',hd',hW'⟩ := h'
  exact ⟨U ∩ U',fun z => W z + W' z,hU.inter hU',
    fun z hz => (hd z hz.1).add (hd' z hz.2), fun p hp =>
      ⟨⟨(hW p hp).1,(hW' p hp).1⟩, congrArg₂ (· + ·) (hW p hp).2 (hW' p hp).2⟩⟩

private theorem Extension.sum {ι : Type*} (s : Finset ι)
    (f : ι → ExternalMomenta ℝ nf na → ℂ) (h : ∀ i ∈ s, Extension (P := P) (f i)) :
    Extension (P := P) (fun p => ∑ i ∈ s, f i p) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨univ,0,isOpen_univ,fun _ _ => differentiableAt_const _,
      fun _ _ => ⟨mem_univ _,?_⟩⟩
    simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    exact (h.1.add (ih h.2)).congr (fun p _ => Finset.sum_insert hi)

private theorem centre_mem (hp : Regulated P) :
    (0 : ExternalMomenta ℝ nf na) ∈ momentumRegion P nf na := by
  have hr := radius_pos hp
  have hm := add_pos hp.hm hr
  refine ⟨by simp,fun _ => ?_,fun _ => ?_,fun _ => ?_⟩
  all_goals simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Minkowski.dot_eq]
  · norm_num
    positivity
  · norm_num
    positivity
  · split_ifs <;> norm_num <;> positivity

private theorem Extension.connected {f : ExternalMomenta ℝ nf na → ℂ} (hp : Regulated P)
    (h : Extension (P := P) f) :
    ∃ U : Set (ExternalMomenta ℂ nf na), ∃ W : ExternalMomenta ℂ nf na → ℂ,
      IsOpen U ∧ IsPreconnected U ∧ (∀ z ∈ U, DifferentiableAt ℂ W z) ∧
      ∀ p ∈ momentumRegion P nf na, complexMomenta p ∈ U ∧ W (complexMomenta p) = f p := by
  obtain ⟨U,W,hU,hd,hW⟩ := h
  let S := complexMomenta '' momentumRegion P nf na
  let z := complexMomenta (0 : ExternalMomenta ℝ nf na)
  let U' := connectedComponentIn U z
  have he : Continuous (complexMomenta (nf := nf) (na := na)) := by
    unfold complexMomenta
    fun_prop
  have hs : IsPreconnected S := (region_preconnected hp).image _ he.continuousOn
  have hz : z ∈ S := ⟨0,centre_mem hp,rfl⟩
  have hsub : S ⊆ U := by
    rintro _ ⟨p,hp',rfl⟩
    exact (hW p hp').1
  have hSU : S ⊆ U' := hs.subset_connectedComponentIn hz hsub
  refine ⟨U',W,hU.connectedComponentIn,isPreconnected_connectedComponentIn,?_,?_⟩
  · exact fun w hw => hd w (connectedComponentIn_subset U z hw)
  · exact fun p hp' => ⟨hSU ⟨p,hp',rfl⟩,(hW p hp').2⟩

variable {D : Ct} {a b : Fin nf → Fin 4} {μ : Fin na → Fin 4}

/-- Every finite 1PI sum of the stated orders extends to a holomorphic function on a
connected open complex neighbourhood of the real subthreshold region. -/
theorem wickSum_holomorphic (hp : Regulated P)
    (hD : IsRenormalizedThrough P (electronFlavors P) D leptonRep 3)
    (Sel : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind},
      Contraction nf na κ → Grading κ → Prop)
    (K : ℕ) (hk : (nf = 1 ∧ na = 1 ∧ K ≤ 9) ∨
      (nf = 1 ∧ na = 0 ∧ K ≤ 6) ∨ (nf = 0 ∧ na = 2 ∧ K ≤ 6))
    (hc : ∀ {N : ℕ} {κ : Fin N → Wick.VertexKind}
      (C : Contraction nf na κ) (g : Grading κ),
      gradedOrder κ g = K → Sel C g → IsOnePI C) :
    ∃ U : Set (ExternalMomenta ℂ nf na), ∃ W : ExternalMomenta ℂ nf na → ℂ,
      IsOpen U ∧ IsPreconnected U ∧ (∀ z ∈ U, DifferentiableAt ℂ W z) ∧
      ∀ p ∈ momentumRegion P nf na, complexMomenta p ∈ U ∧
        W (complexMomenta p) = wickSum P D nf na Sel K p a b μ := by
  have hl : (nf = 1 ∧ na = 1) ∨ (nf = 1 ∧ na = 0) ∨ (nf = 0 ∧ na = 2) := by
    rcases hk with ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩ | ⟨h₁,h₂,_⟩
    · exact .inl ⟨h₁,h₂⟩
    · exact .inr (.inl ⟨h₁,h₂⟩)
    · exact .inr (.inr ⟨h₁,h₂⟩)
  have hn : 0 < nf + na := by
    rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  apply Extension.connected hp
  unfold wickSum
  refine Extension.sum _ _ fun N _ => Extension.scale ?_ _
  refine Extension.sum _ _ fun κ _ => Extension.sum _ _ fun g hg =>
    Extension.sum _ _ fun C hC => Extension.scale ?_ _
  have hg' := (Finset.mem_filter.mp hg).2
  have hC' := hc C g hg' (Finset.mem_filter.mp hC).2
  have ho : (0 < nf ∧ gradedOrder κ g ≤ 9) ∨ gradedOrder κ g ≤ 6 := by
    rw [hg']
    rcases hk with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;> omega
  obtain ⟨U,W,hU,_,hd,hW⟩ := energyLimit_holomorphic (a := a) (b := b) (μ := μ)
    hp hD hC' hl ho
  have hExt : Extension (P := P) (fun p => energyLimit P D C g p a b μ) :=
    ⟨U,W,hU,hd,hW⟩
  apply hExt.congr
  intro p hp'
  have ht := energyOffset_ok (region_offsets hp hC' hl hp')
  exact (energyLimit_eq hp hD hC' hn ho ht).2.2.2.symm

end

end QED.GradedProof.Bridge

end
