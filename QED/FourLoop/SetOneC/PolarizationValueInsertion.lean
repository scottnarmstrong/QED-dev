/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueDensity
public import QED.FourLoop.Results.GroupLimitC

/-!
# The insertions of the dressed polarization

The insertions with a level-`1` electron counterterm are the fourth-order loops with a level-`0`
counterterm. Since the charge and kinetic parts of the share agree, only the mass part survives as
`ε → 0⁺`: the limit is the unit mass insertion times `-e⁴ / (32 π⁴) ∫ density · valueShift`
(`insertion_limit`). The level-`2` photon counterterm adds `-e⁶ d₃` times the transverse tensor
(`photon_tree`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set Complex QED.WickModel QED.OrderNine QED.Graded
open QED.GradedProof.RPi4
open QED.GradedProof.VP2 (repF0 repF1 repG0 repG1 val0)
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel
open QED.Numerical.Level
open QED.FourLoop.Shares
open scoped Real

namespace QED.FourLoop.DressedLoop.PolarizationValue

noncomputable section

variable {X : Params} {D : Ct} {k : Fin 4 → ℝ} {μ ν : Fin 4}

/-- The integral of `valueShift` over the bubble weight. -/
def massTotal (X : Params) : ℝ := Solitary.integralOf X (Solitary.valueShift X)

/-- The counterterms of the dressed polarization. -/
def dressedCt (X : Params) (D : Ct) : Ct := withPhotonShare D (dressedShare X D)

theorem share_eq (hX : Physical X) (hD : lower X D) :
    (dressedShare X D).1 = triple (Solitary.portion X) := by
  obtain ⟨w, hw⟩ := existsUnique_isDressedVPShareOnShell hX hD
  exact congrArg Prod.fst ((hw _).mp ((isDressedVPShareOnShell_iff hX hD _).mpr rfl))

theorem dressedCt_one (hX : Physical X) (hD : lower X D) (f : Fields) :
    (dressedCt X D).d₁ f 1 = (Solitary.portion X).charge ∧
      (dressedCt X D).d₂ f 1 = (Solitary.portion X).kinetic ∧
        (dressedCt X D).dm f 1 = (Solitary.portion X).mass := by
  simp [dressedCt, withPhotonShare, Counterterms.withLevel, share_eq hX hD, triple]

theorem dressedCt_agree (X : Params) (D : Ct) : Agree (cleared (dressedCt X D) 2) D 1 :=
  ⟨fun f j hj => by simp [dressedCt, withPhotonShare, cleared, replaceAt, Counterterms.withLevel,
      show j ≠ 1 by omega, show j ≠ 2 by omega],
    fun j hj => by simp [dressedCt, withPhotonShare, cleared, replaceAt, Counterterms.withLevel,
      show j ≠ 1 by omega, show j ≠ 2 by omega]⟩

/-- **The limit of the insertions with the level-`1` electron counterterms.** -/
theorem insertion_limit (hX : Physical X) (hD : lower X D)
    (hk : -(4 * X.m ^ 2) < Minkowski.dot k k) :
    Tendsto (fun ε => vacuumPolarizationSelPart { X with ε } (flavors X) (cleared (dressedCt X D) 2)
      InsertionSel 3 k μ ν) (𝓝[>] 0)
      (𝓝 (I * (((-(X.e ^ 4 / (32 * π ^ 4)) * massTotal X : ℝ) : ℂ) * insertion X k μ ν))) := by
  have h := hX.toRegulated
  have hm := h.hm
  have hg := Flavour.mass_ge h
  have h1 := block_charge h
  have h2 := block_mass h
  set F := lowered X.e (dressedCt X D) with hF
  have hd : ∀ f, F.d₁ f 0 = F.d₂ f 0 := fun f => by
    obtain ⟨a, b, -⟩ := dressedCt_one hX hD f
    simp [hF, lowered, a, b, Solitary.portion]
  have hu : ∀ f, F.d₁ f 0 = F.d₁ (leptonRep f) 0 ∧ F.d₂ f 0 = F.d₂ (leptonRep f) 0 ∧
      F.dm f 0 = F.dm (leptonRep f) 0 := fun f => by
    obtain ⟨a, b, c⟩ := dressedCt_one hX hD f
    obtain ⟨a', b', c'⟩ := dressedCt_one hX hD (leptonRep f)
    simp [hF, lowered, a, b, c, a', b', c']
  have hu' := fun f => (hu f).2
  have t0 := tendsto_gauge_add_d₂ X (flavors X) F leptonRep hm hg rep_idem h1 h2 hu hd hk μ ν
  have t1 := tendsto_wCl_F0 X (flavors X) (ctδ F) leptonRep hm hg rep_idem h1 h2
    (hD_ctδ F leptonRep hu') hk μ ν
  have t2 := tendsto_wCl_F1 X (flavors X) (ctδ F) leptonRep hm hg rep_idem h1 h2
    (hD_ctδ F leptonRep hu') hk μ ν
  have hl := (wCl_F_eq_fLim (flavors X) leptonRep hm hg rep_idem h1 h2 X h.he F hu' hk μ ν).trans
    (fLim_const h _ hk)
  have hw : X.e ^ 2 * (F.dm (.inl 0) 0 - F.d₂ (.inl 0) 0) =
      -(X.e ^ 4 / (32 * π ^ 4)) * massTotal X := by
    obtain ⟨-, b, c⟩ := dressedCt_one hX hD (.inl 0)
    simp only [hF, lowered, b, c, Solitary.portion, massTotal]
    ring
  rw [hw] at hl
  have ht := ((t0.add (t1.add t2)).const_mul I)
  rw [zero_add, hl] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hv := insertion_value { X with ε } (dressedCt X D) k μ ν
  refine Eq.trans ?_ hv.symm
  refine congrArg _ ?_
  change _ = val0 { X with ε } (flavors X) F k μ ν repG0 +
    val0 { X with ε } (flavors X) F k μ ν repG1 +
    val0 { X with ε } (flavors X) F k μ ν repF0 + val0 { X with ε } (flavors X) F k μ ν repF1
  rw [val0_F0_split X (flavors X) F leptonRep hm hg rep_idem h1 h2 hu hε k μ ν,
    val0_F1_split X (flavors X) F leptonRep hm hg rep_idem h1 h2 hu hε k μ ν]
  ring

/-- **The level-`2` photon counterterm** at any external momentum. -/
theorem photon_tree (P : Params) (E : Ct) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    vacuumPolarizationSelPart P (flavors P) E PhotonSel 3 k μ ν =
      vacuumPolarizationSelPart P (flavors P) (cleared E 2) PhotonSel 3 k μ ν -
        ((P.e ^ 6 * E.d₃ 2 : ℝ) : ℂ) * GradedProof.VP2.vpT k μ ν := by
  have hs : ∀ G : Ct, selectedPart P (flavors P) G 0 2 PhotonSel 6 ![] ![] ![k, -k]
      ![] ![] ![μ, ν] = selectedPart P (flavors P) G 0 2 TreeSel (6 + 0) ![] ![] ![k, -k] ![] ![]
      ![μ, ν] := by
    intro G
    unfold selectedPart
    refine Finset.sum_congr rfl fun N _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
      Finset.sum_congr rfl fun g hg => ?_)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (tree_sel (Finset.mem_filter.mp hg).2).symm
  have ha : Agree E (cleared E 2) 2 := below_symm (below E 2 0)
  have h₁ := Shares.difference tree_proper (j := 0) (by decide) trees_photon P (flavors P) ha
    ![] ![] ![k, -k] ![] ![] ![μ, ν]
  rw [← hs, ← hs] at h₁
  have h₂ := photon_plus P (flavors P) _ _ (k := 1) ha k μ ν
  have h₃ : (cleared E 2).d₃ 2 = 0 := by simp [cleared, replaceAt, Counterterms.withLevel]
  simp only [vacuumPolarizationPart, GradedProof.GEx2.vpT, h₃, Nat.reduceAdd, Nat.reduceMul] at h₂
  have h₄ := congrArg (fun z => (1 / I) * z) h₁
  simp only [mul_sub, Nat.add_zero] at h₄
  simp only [vacuumPolarizationSelPart, GradedProof.VP2.vpT]
  push_cast at h₂ ⊢
  linear_combination h₄ + h₂

/-- **The dressed polarization as graphs, insertions and photon counterterm.** -/
theorem dressed_split (X : Params) (D : Ct) (ε : ℝ) (k : Fin 4 → ℝ) (μ ν : Fin 4) :
    dressedPolarization X D ε k μ ν =
      vacuumPolarizationSelPart { X with ε } (flavors X) D DressedSel 3 k μ ν +
        vacuumPolarizationSelPart { X with ε } (flavors X) (cleared (dressedCt X D) 2)
          InsertionSel 3 k μ ν -
        ((X.e ^ 6 * (dressedCt X D).d₃ 2 : ℝ) : ℂ) * GradedProof.VP2.vpT k μ ν := by
  refine (photon_tree { X with ε } (dressedCt X D) k μ ν).trans ?_
  rw [photon_split]
  have := dressed_congr (dressedCt_agree X D) { X with ε } k μ ν
  exact congrArg₂ _ (congrArg₂ _ this rfl) rfl

/-- The photon condition of the share. -/
theorem dressed_null (hX : Physical X) (hD : lower X D) (hk : Minkowski.dot k k = 0) :
    Tendsto (fun ε => dressedPolarization X D ε k μ ν) (𝓝[>] 0) (𝓝 0) :=
  ((isDressedVPShareOnShell_iff hX hD _).mpr rfl).2 k hk μ ν

end

end QED.FourLoop.DressedLoop.PolarizationValue

end
