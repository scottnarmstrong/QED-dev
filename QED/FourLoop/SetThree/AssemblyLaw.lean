/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.AssemblyRows
public import QED.FourLoop.Roster.SoftDifference
public import QED.FourLoop.Groups.LabelsThree
public import QED.FourLoop.Groups.TransferThree
import QED.FourLoop.OpenLine.OpenFixed

/-!
# Covariance of the amplitude of group III

The amplitude `markedVertex` of group III with its counterterms is the sum of two selections of
graphs, at two different choices of the counterterms. For each of them the limit `ε → 0⁺` exists on
the mass shell and is covariant. `markedVertex_law` states this for the sum.
-/

@[expose] public section

open Complex Matrix
open QED.TwoLoop.LimitCovariance QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.Dirac (vecAct)
open QED.WickModel QED.ChainProof
open QED.OrderNine QED.OrderNine.Campaign
open QED.ChainPilot.KS (Physical)
open QED.FourLoop.Shares (withLineShares)
open QED.ThreeLoop (noLoopRemainder)

namespace QED.FourLoop.SetThree

/-- Two amplitudes with a covariant limit, possibly at different counterterms: their sum has a
covariant limit. -/
theorem law_add {Y Z W : Amplitude} {P : Params} {D D₁ D₂ : Ct} (H : Soft.Law Y P D₁)
    (G : Soft.Law Z P D₂) (hW : ∀ p' p, W P D p' p = Y P D₁ p' p + Z P D₂ p' p) :
    Soft.Law W P D := by
  have e {p' p} (hs : IsPairQ P.m p' p) {V U} (hV : Soft.relation Y P D₁ p' p V)
      (hU : Soft.relation Z P D₂ p' p U) : Soft.relation W P D p' p (V + U) := by
    intro μ i j
    rw [show W P D p' p = _ from hW p' p]
    exact (hV μ i j).add (hU μ i j)
  refine ⟨⟨H.cov.pos, fun _ _ hs => ?_, fun _ _ _ _ _ h k => Soft.unique h k, ?_⟩, ?_, ?_⟩
  · obtain ⟨V, hV⟩ := H.cov.exists' _ _ hs
    obtain ⟨U, hU⟩ := G.cov.exists' _ _ hs
    exact ⟨_, e hs hV hU⟩
  · intro M S T hM p' p hs ho hi V W hv hw μ
    have ht := QED.PowerCounting.Joint.lift_pair hM hs ho hi
    obtain ⟨V₁, h₁⟩ := H.cov.exists' _ _ hs
    obtain ⟨V₂, h₂⟩ := G.cov.exists' _ _ hs
    obtain ⟨W₁, k₁⟩ := H.cov.exists' _ _ ht
    obtain ⟨W₂, k₂⟩ := G.cov.exists' _ _ ht
    rw [Soft.unique hv (e hs h₁ h₂), Soft.unique hw (e ht k₁ k₂), Pi.add_apply, mul_add, add_mul,
      H.cov.cov _ _ _ hM _ _ hs ho hi _ _ h₁ k₁, G.cov.cov _ _ _ hM _ _ hs ho hi _ _ h₂ k₂]
    simp only [vecAct, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · intro p' p hs V W hv hw μ
    have ht := isPairQ_swap hs
    obtain ⟨V₁, h₁⟩ := H.cov.exists' _ _ hs
    obtain ⟨V₂, h₂⟩ := G.cov.exists' _ _ hs
    obtain ⟨W₁, k₁⟩ := H.cov.exists' _ _ ht
    obtain ⟨W₂, k₂⟩ := G.cov.exists' _ _ ht
    rw [Soft.unique hv (e hs h₁ h₂), Soft.unique hw (e ht k₁ k₂), Pi.add_apply, Pi.add_apply,
      transpose_add, mul_add, add_mul, mul_add, add_mul, H.mirror _ _ hs _ _ h₁ k₁,
      G.mirror _ _ hs _ _ h₂ k₂]
  · intro p' p hs V hv μ
    obtain ⟨V₁, h₁⟩ := H.cov.exists' _ _ hs
    obtain ⟨V₂, h₂⟩ := G.cov.exists' _ _ hs
    rw [Soft.unique hv (e hs h₁ h₂), Pi.add_apply, QED.GradedProof.SE2Real.sharp_add,
      H.fixed _ _ hs _ h₁, G.fixed _ _ hs _ h₂]

/-- **The amplitude of group III with its counterterms has a covariant limit on the mass shell**, at
all admissible regulators. -/
theorem markedVertex_law {X : Params} {D : Ct} (h : Physical X) (hd : lower X D) :
    Soft.Law markedVertex X D := by
  have hu := PowerCounting.uniform hd (flavors X)
  have h1 := Soft.on_job h.toRegulated (uniform_noLoopRemainder hu (dressedLineShare X D).1)
    (j := .III) (by decide) (by decide)
  rw [raw_III_shape] at h1
  have h2 : Soft.Law (shapeAmplitude fun C g => IsDressedLineInsertion C g) X
      (withLineShares D (dressedLineShare X D).1 (dressedLineShare X D).2) :=
    Soft.law_uniform h.toRegulated (uniform_above (Shares.uniform_withLevel hu _) _ _) _
      (fun _ _ hs => ⟨GradedMirror.isOnePI_ccC hs.1, SetEMirror.isOpenLineOnly_ccC hs.2.1, hs.2.2⟩)
      fun _ _ hs => hs.1
  exact law_add h1 h2 fun _ _ => rfl

end QED.FourLoop.SetThree

end
