/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
Adapted from QED-dev, QED.ChainProof.SetECtProjGraph, at general loop count.
-/
module


public import QED.FourLoop.OpenLine.OpenGrowthPolynomial
public import QED.FourLoop.OpenLine.OpenMotion

/-!
# The actual open-word numerator and a strict bound on its total degree
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)
variable (S : ProjLines L (Fields n L)) (e : Fin (t+1) ≃ Fields n L)

theorem formal (μ i j : Fin 4) :
    Formal (∑ i, projDeg κ O i) (fun z => Motion.poly O Q U S 0 μ i j 0 z) := by
  classical
  let w : Fin (n+1) → ℕ := Fin.cases 0 (fun l => if κ (O.ord l.succ) = .fermionCt then 1 else 0)
  let v : Fin n → ℕ := fun _ => 1
  have hd : ∑ i, projDeg κ O i = ∑ i, w i + ∑ i, v i := by
    rw [Fintype.sum_sum_type,Fin.sum_univ_succ]
    simp [w,v,projDeg,Finset.sum_add_distrib,add_comm]
  rw [hd]
  refine Formal.left _ (Formal.sum fun r => Formal.left _ ?_)
  refine FormalM.ordered n (w:=w) (v:=v) ?_ (fun l => FormalM.slash S (.inl l) _ _) i j
  intro l
  refine Fin.cases ?_ (fun l => ?_) l
  · have h := O.h0
    unfold vtxC
    split
    · exact FormalM.const _
    · exact FormalM.const _
    · exact absurd ‹_› h
    · exact FormalM.const _
  · simp only [w,Fin.cases_succ]
    generalize κ (O.ord l.succ) = k
    cases k
    · exact FormalM.const _
    · exact FormalM.const _
    · simp only [ite_true]
      exact FormalM.slash S (.inl l) _ _
    · exact FormalM.const _

theorem retained (h : Standard C) (hl : 0 < L) :
    ∃ i : Fin n, κ (O.ord i.succ) ≠ .fermionCt := by
  let g := O.phot ⟨0,hl⟩
  have := h.ordered g
  let j : Fin n := ⟨g.1.1.val,by omega⟩
  obtain ⟨i,hi⟩ := O.hline.2 (h.strand j)
  refine ⟨i,fun he => ?_⟩
  have hn : 0 < (κ g.1.1).photonSlots := Nat.zero_lt_of_lt g.1.2.isLt
  rw [← O.hhead, hi, h.head_at, show j.castSucc = g.1.1 from Fin.ext rfl] at he
  rw [he] at hn
  exact Nat.not_lt_zero _ hn

theorem strict (h : Standard C) (hl : 0 < L) :
    ∑ i, (projDeg κ O ∘ e) i + 4 * L < 2 * (t+1) := by
  have hc := Fintype.card_congr e
  simp [Fields] at hc
  simp only [Function.comp_apply]
  rw [e.sum_comp,Fintype.sum_sum_type]
  obtain ⟨i,hi⟩ := retained O h hl
  have hb : ∑ i : Fin n, projDeg κ O (.inl i) < ∑ _i : Fin n, 2 := by
    apply Finset.sum_lt_sum
    · intro j _
      simp [projDeg]
      split <;> omega
    · exact ⟨i,Finset.mem_univ _,by simp [projDeg,hi]⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hb
  rw [show ∑ i : Fin L × Bool, projDeg κ O (.inr i) = 0 by simp [projDeg]]
  omega

end Shell

end
end QED.OpenCatalogue.Routing
end
