/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Allocation
public import QED.ChainProof.SetESplitMain
public import QED.ChainProof.SetDWardSoftTensor
public import QED.ChainProof.SetDPauliVertex
import QED.Wick.ClassificationSmall

/-!
# The counterterms of group V satisfy the on-shell conditions of the open line

`isOpenLineOnShell_remainder`: if the parts of the groups II and III are subtracted from the
counterterms of the full theory, the rest satisfies the on-shell conditions and the normalization of
the charge for the graphs with one open line, at the orders `e²`, `e⁴` and `e⁶`.

At order `e⁶` the graphs of the full theory divide into those with one open line, the fourth-order
vacuum polarization, two vacuum polarizations on one line, one vacuum polarization with a second
photon, and light-by-light scattering. The conditions for the first class are the difference of the
others. The charge from light-by-light scattering vanishes.
-/

@[expose] public section

open QED QED.WickModel QED.OrderNine QED.FourLoop QED.Graded
open QED.ChainPilot.KS (Physical)
open QED.ChainProof.SetESplit
open Filter Topology Matrix

namespace QED.FourLoop.GroupV

noncomputable section

/-- All vertices of a self-energy graph lie on the open line. -/
def IsOpenSelfEnergy {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 0 κ) : Prop :=
  ∀ t : Fin N, ∃ v : Wick.FermionVertex κ, v.1 = t ∧ C.1.1.SameCycle (.inl 0) (.inr v)

/-- **The conditions on the counterterms of the open line** through order `e⁶`: the electron mass is
the position of the pole, its residue is `1`, and the charge is that at zero momentum transfer. Only
graphs with one open line and no closed loop enter. -/
def IsOpenLineOnShell (P : Params) (X : Ct) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
    Graded.IsOnShellSelAt P (flavors P) X (fun C _ => IsOnePI C ∧ IsOpenSelfEnergy C)
      (flavors P).openLine j ∧
    Graded.IsChargeNormalizedSelAt P (flavors P) X
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsOpenLineOnly C) (flavors P).openLine j

section RowAudit

open QED.OrderNine.Campaign QED.OrderNine.Campaign.Source

open QED.TwoLoop.Relabel QED.GradedProof.VP2

open scoped QED.TwoLoop.Enumeration

variable {N na : ℕ} {κ κ' : Fin N → Wick.VertexKind}

/-- The photon of an open-line vertex joins the indicated closed cycle. -/
private def lightLink (C : Contraction 1 1 κ) (u a : Wick.FermionVertex κ) : Prop :=
  ∃ s : Wick.PhotonSlot κ, s.1 = a.1 ∧ ∃ x : Wick.PhotonSlot κ, C.1.2 (.inr s) = .inr x ∧
    ∃ v : Wick.FermionVertex κ, v.1 = x.1 ∧ C.1.1.SameCycle (.inr u) (.inr v)

private instance (C : Contraction 1 1 κ) (u a : Wick.FermionVertex κ) :
    Decidable (lightLink C u a) := by
  letI tail (x : Wick.PhotonSlot κ) : Decidable (∃ v : Wick.FermionVertex κ,
      v.1 = x.1 ∧ C.1.1.SameCycle (.inr u) (.inr v)) := inferInstance
  unfold lightLink
  infer_instance

/-- The vertex `u` lies on a closed cycle that carries the external photon and three photons to `a`,
`b`, `c`. -/
private def lightLoop (C : Contraction 1 1 κ) (a b c u : Wick.FermionVertex κ) : Prop :=
  (∀ i : Fin 1, ¬ C.1.1.SameCycle (.inl i) (.inr u)) ∧
  (∃ s : Wick.PhotonSlot κ, s.1 = u.1 ∧ C.1.2 (.inl 0) = .inr s) ∧
  (∀ t : Fin N, t = a.1 ∨ t = b.1 ∨ t = c.1 ∨
    ∃ v : Wick.FermionVertex κ, v.1 = t ∧ C.1.1.SameCycle (.inr u) (.inr v)) ∧
  lightLink C u a ∧ lightLink C u b ∧ lightLink C u c

private instance (C : Contraction 1 1 κ) (a b c u : Wick.FermionVertex κ) :
    Decidable (lightLoop C a b c u) := by unfold lightLoop; infer_instance

/-- The set-(d) test checks each photon attachment as soon as its vertex is chosen. -/
private def lightTest (C : Contraction 1 1 κ) : Prop :=
  (∀ t, κ t = .gauge) ∧ ∃ a, C.1.1 (.inl 0) = .inr a ∧
    ∃ b, C.1.1 (.inr a) = .inr b ∧ ∃ c, C.1.1 (.inr b) = .inr c ∧ C.1.1 (.inr c) = .inl 0 ∧
    ∃ u, lightLoop C a b c u

private instance (C : Contraction 1 1 κ) : Decidable (lightTest C) := by
  unfold lightTest
  infer_instance

/-- Reordering the witnesses preserves the light-by-light selection. -/
private theorem lightTest_iff (C : Contraction 1 1 κ) : lightTest C ↔ ThreeLoop.IsSetD C := by
  constructor
  · rintro ⟨hg, a, ha, b, hb, c, hc, he, u, hu, ⟨s, hs, hs'⟩, hall,
      ⟨sa, hsa, xa, hxa, va, hva, hca⟩, ⟨sb, hsb, xb, hxb, vb, hvb, hcb⟩,
      ⟨sc, hsc, xc, hxc, vc, hvc, hcc⟩⟩
    exact ⟨hg, a, b, c, u, sa, sb, sc, s, xa, xb, xc, ha, hb, hc, he, hu, hall,
      hs, hs', hsa, hsb, hsc, hxa, hxb, hxc, va, vb, vc, hva, hvb, hvc, hca, hcb, hcc⟩
  · rintro ⟨hg, a, b, c, u, sa, sb, sc, s, xa, xb, xc, ha, hb, hc, he, hu, hall,
      hs, hs', hsa, hsb, hsc, hxa, hxb, hxc, va, vb, vc, hva, hvb, hvc, hca, hcb, hcc⟩
    exact ⟨hg, a, ha, b, hb, c, hc, he, u, hu, ⟨s, hs, hs'⟩, hall,
      ⟨sa, hsa, xa, hxa, va, hva, hca⟩, ⟨sb, hsb, xb, hxb, vb, hvb, hcb⟩,
      ⟨sc, hsc, xc, hxc, vc, hvc, hcc⟩⟩

/-- A fourth-order vacuum polarization on the photon of a second-order graph. -/
private def twoLoopVP : {na : ℕ} → Contraction 1 na κ → Prop
  | 0, C => Shares.IsTwoLoopVPSelfEnergy C
  | 1, C => ThreeLoop.IsSetA C
  | _+2, _ => False

/-- Two second-order vacuum polarizations on the photon of a second-order graph. -/
private def vpChain : {na : ℕ} → Contraction 1 na κ → Prop
  | 0, C => Shares.IsVPChainSelfEnergy 2 C
  | 1, C => VPChain.IsVPChain 2 C
  | _+2, _ => False

/-- A light-by-light graph, set (d) at three loops. -/
private def light : {na : ℕ} → Contraction 1 na κ → Prop
  | 1, C => ThreeLoop.IsSetD C
  | 0, _ | _+2, _ => False

private instance (C : Contraction 1 na κ) : Decidable (twoLoopVP C) := by
  rcases na with _ | _ | n
  · exact decidable_of_iff _ (Shares.test_selfA C).symm
  · exact decidable_of_iff _ (Shares.test_vertexA C).symm
  · exact isFalse id

private instance (C : Contraction 1 na κ) : Decidable (vpChain C) := by
  rcases na with _ | _ | n
  · exact decidable_of_iff _ (Shares.test_selfC C).symm
  · exact decidable_of_iff _ (Shares.test_vertexC C).symm
  · exact isFalse id

private instance (C : Contraction 1 na κ) : Decidable (light C) := by
  rcases na with _ | _ | n
  · exact isFalse id
  · exact decidable_of_iff _ (lightTest_iff C)
  · exact isFalse id

/-- The levels at which the counterterms of the open line change. -/
private abbrev changed (k : ℕ) : Prop := k = 1 ∨ k = 2

private instance (k : ℕ) (g : Grading κ) : Decidable (SingleRaised (· = k) g) := by
  unfold SingleRaised
  infer_instance

private instance (g : Grading κ) : Decidable (Unraised changed g) := by
  unfold Unraised
  infer_instance

/-- The only shared rows are the local tree and the open-line level-one insertions. -/
private def ThirdCases (C : Contraction 1 na κ) (g : Grading κ) : Prop :=
  (N = 1 ∧ OnLine C ∧ ¬ light C ∧ SingleRaised (· = 2) g) ∨
  (N ≠ 1 ∧ ((OnLine C ∧ ¬ twoLoopVP C ∧ ¬ vpChain C ∧ ¬ light C ∧
      ((Shares.HasSetC C g ∧ SingleRaised (· = 1) g) ∨
        (¬ Shares.HasSetC C g ∧ Unraised changed g))) ∨
    (¬ OnLine C ∧ Unraised changed g ∧
      ((twoLoopVP C ∧ ¬ vpChain C ∧ ¬ Shares.HasSetC C g ∧ ¬ light C) ∨
       (vpChain C ∧ ¬ twoLoopVP C ∧ ¬ Shares.HasSetC C g ∧ ¬ light C) ∨
       (Shares.HasSetC C g ∧ ¬ twoLoopVP C ∧ ¬ vpChain C ∧ ¬ light C) ∨
       (light C ∧ ¬ twoLoopVP C ∧ ¬ vpChain C ∧ ¬ Shares.HasSetC C g)))))

private instance (C : Contraction 1 na κ) (g : Grading κ) : Decidable (ThirdCases C g) := by
  unfold ThirdCases
  infer_instance

/-- The even self-energy representatives have the prescribed share support. -/
private theorem third_sigma_rows : ∀ n : Fin 7, ∀ e ∈ Sigma.table.even n.val,
    ThirdCases e.rep e.grad := by decide +kernel

/-- The even vertex representatives have the prescribed share support. -/
private theorem third_gamma_rows : ∀ n : Fin 8, ∀ e ∈ Gamma.table.even n.val,
    ThirdCases e.rep e.grad := by decide +kernel

/-- Odd-loop rows cannot enter any of the remainder or share selections. -/
private def OddCases (C : Contraction 1 na κ) (g : Grading κ) : Prop :=
  N ≠ 1 ∧ ¬ OnLine C ∧ ¬ twoLoopVP C ∧ ¬ vpChain C ∧ ¬ Shares.HasSetC C g ∧ ¬ light C

private instance (C : Contraction 1 na κ) (g : Grading κ) : Decidable (OddCases C g) := by
  unfold OddCases
  infer_instance

private theorem odd_sigma_rows : ∀ n : Fin 7,
    ∀ e ∈ (Sigma.table.rows n.val).filter (·.discard), OddCases e.rep e.grad := by decide +kernel

private theorem odd_gamma_rows : ∀ n : Fin 8,
    ∀ e ∈ (Gamma.table.rows n.val).filter (·.discard), OddCases e.rep e.grad := by decide +kernel

/-- A relabelling and its inverse preserve the grading at every vertex. -/
private theorem gradMap_back (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (hκ' : ∀ t, κ (π.symm t) = κ' t) (g : Grading κ) :
    gradMap π.symm hκ' (gradMap π hκ g) = g := by
  funext t
  change g ((ctMap π hκ).symm ((ctMap π.symm hκ').symm t)) = g t
  exact congrArg g (Subtype.ext (π.symm_apply_apply t.1))

/-- Preservation under all vertex permutations also gives reflection. -/
private theorem selection_relabel_iff {S : Shares.Selection 1 na}
    (hf : ∀ {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} (π : Equiv.Perm (Fin N))
      (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 na κ) (g : Grading κ),
      S C g → S (relabelK π hκ C) (gradMap π hκ g))
    (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t) (C : Contraction 1 na κ) (g : Grading κ) :
    S (relabelK π hκ C) (gradMap π hκ g) ↔ S C g := by
  refine ⟨fun h => ?_, hf π hκ C g⟩
  have hκ' (t : Fin N) : κ (π.symm t) = κ' t := by rw [← hκ, Equiv.apply_symm_apply]
  simpa only [Shares.relabel_back π hκ hκ', gradMap_back π hκ hκ' g] using
    hf π.symm hκ' (relabelK π hκ C) (gradMap π hκ g) h

/-- The intrinsic two-loop polarization tests transport across row relabellings. -/
private theorem twoLoopVP_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 na κ) (g : Grading κ) : twoLoopVP (relabelK π hκ C) ↔ twoLoopVP C := by
  apply selection_relabel_iff (S := fun C _ => twoLoopVP C) _ π hκ C g
  intro _ _ _ π hκ C _ h
  rcases na with _ | _ | n
  · exact Shares.twoLoop_relabel π hκ h
  · exact ChainProof.SetALink.isSetA_relabelK π hκ h
  · exact h

/-- The chain selection transports across row relabellings. -/
private theorem vpChain_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 na κ) (g : Grading κ) : vpChain (relabelK π hκ C) ↔ vpChain C := by
  apply selection_relabel_iff (S := fun C _ => vpChain C) _ π hκ C g
  intro _ _ _ π hκ C _ h
  rcases na with _ | _ | n
  · exact Shares.chain_relabel π hκ h
  · exact ChainProof.Enum.isVPChain_relabelK π hκ h
  · exact h

/-- The light-by-light selection transports across row relabellings. -/
private theorem light_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 na κ) (g : Grading κ) : light (relabelK π hκ C) ↔ light C := by
  apply selection_relabel_iff (S := fun C _ => light C) _ π hκ C g
  intro _ _ _ π hκ C _ h
  rcases na with _ | _ | n
  · exact h
  · exact ChainProof.SetDLink.isSetD_relabelK π hκ h
  · exact h

/-- Both the photon-kind check and all three dressed-line clauses survive relabelling. -/
private theorem setC_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (C : Contraction 1 na κ) (g : Grading κ) :
    Shares.HasSetC (relabelK π hκ C) (gradMap π hκ g) ↔ Shares.HasSetC C g := by
  apply selection_relabel_iff (S := Shares.HasSetC) _ π hκ C g
  intro M k k' π hκ C g h
  have hsc := Shares.cycle_relabel π hκ C
  obtain ⟨hph, hh⟩ := h
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
    simpa only [gradMap, Equiv.symm_apply_apply] using
      hph t (by simpa only [show k' (ctMap π hκ t).1 = k t.1 from hκ _] using ht)
  · rcases hh with ⟨t₀, hk, hr⟩ | ⟨u, w, hu, hw, hn, h₁, h₂, hr⟩ | ⟨hall, t₀, h₁, hs⟩
    · refine Or.inl ⟨π t₀, (hκ t₀).trans hk, fun t => ?_⟩
      obtain ⟨t, rfl⟩ := π.surjective t
      rcases hr t with rfl | ⟨v, rfl, hv⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fvMap π hκ v, rfl, (hsc (.inl 0) (.inr v)).2 hv⟩
    · refine Or.inr (Or.inl ⟨fvMap π hκ u, fvMap π hκ w, (hκ _).trans hu, (hκ _).trans hw,
        (fvMap π hκ).injective.ne hn, by rw [relabelK_fst_inr, Equiv.symm_apply_apply, h₁,
            extFK_inr],
        by rw [relabelK_fst_inr, Equiv.symm_apply_apply, h₂, extFK_inr], fun t => ?_⟩)
      obtain ⟨t, rfl⟩ := π.surjective t
      rcases hr t with rfl | rfl | ⟨v, rfl, hv⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨fvMap π hκ v, rfl, (hsc (.inl 0) (.inr v)).2 hv⟩)
    · refine Or.inr (Or.inr ⟨(onLine_relabelK_iff π hκ C).2 hall, ctMap π hκ t₀,
        by simp [gradMap, h₁], fun t => ?_⟩)
      obtain ⟨t, rfl⟩ := (ctMap π hκ).surjective t
      exact congrArg (ctMap π hκ) (hs t)

/-- Changing vertex names preserves the position and level of a single raised counterterm. -/
private theorem single_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (g : Grading κ) (k : ℕ) : SingleRaised (· = k) (gradMap π hκ g) ↔ SingleRaised (· = k) g := by
  unfold SingleRaised
  rw [← (ctMap π hκ).exists_congr_right]
  refine exists_congr fun t => ?_
  rw [← (ctMap π hκ).forall_congr_right]
  have hn (s : CtVertex κ) : ctMap π hκ s ≠ ctMap π hκ t ↔ s ≠ t :=
    not_congr (ctMap π hκ).injective.eq_iff
  simp only [show κ' (ctMap π hκ t).1 = κ t.1 from hκ _, gradMap, Equiv.symm_apply_apply, hn]

/-- Changing vertex names preserves the absence of changed electron levels. -/
private theorem unraised_relabel (π : Equiv.Perm (Fin N)) (hκ : ∀ t, κ' (π t) = κ t)
    (g : Grading κ) : Unraised changed (gradMap π hκ g) ↔ Unraised changed g := by
  unfold Unraised
  rw [← (ctMap π hκ).forall_congr_right]
  exact forall_congr' fun t => by
    simp only [show κ' (ctMap π hκ t).1 = κ t.1 from hκ _, gradMap, Equiv.symm_apply_apply]

/-- Lift both row audits to arbitrary numbered contractions. -/
private theorem third_cases (C : Contraction 1 na κ) (g : Grading κ) (hi : IsOnePI C)
    (hg : gradedOrder κ g = 6 + na) (ha : na ≤ 1) :
    (CyclePilot.HasOddCycle C → OddCases C g) ∧ (¬ CyclePilot.HasOddCycle C → ThirdCases C g) := by
  have rows {na : ℕ} [Rooted 1 na] (T : Source.Table 1 na (6+na)) (hT : T.Complete)
      (hE : ∀ n : Fin (6+na+1), ∀ e ∈ T.even n.val, ThirdCases e.rep e.grad)
      (hO : ∀ n : Fin (6+na+1), ∀ e ∈ (T.rows n.val).filter (·.discard), OddCases e.rep e.grad)
      {N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction 1 na κ) (g : Grading κ)
      (hi : IsOnePI C) (hg : gradedOrder κ g = 6+na) :
      (CyclePilot.HasOddCycle C → OddCases C g) ∧ (¬ CyclePilot.HasOddCycle C → ThirdCases C g) :=
          by
    obtain ⟨hN, hrow⟩ := hT C g hi hg
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hrow
    have hpar := (Source.Table.data hi heq).2.2
    obtain ⟨π, hκ, rfl, rfl⟩ := (identifies e.irreducible hi).mp heq
    constructor
    · intro ho
      have htrue : e.discard = true := Bool.eq_true_of_ne_false (fun h => hpar.mp h ho)
      simpa only [OddCases, onLine_relabelK_iff, twoLoopVP_relabel π hκ _ e.grad,
        vpChain_relabel π hκ _ e.grad, setC_relabel, light_relabel π hκ _ e.grad] using
        hO ⟨N, Nat.lt_succ_of_le hN⟩ e (List.mem_filter.mpr ⟨he, htrue⟩)
    · intro heven
      have hfalse := hpar.mpr heven
      have hmem : e ∈ T.even N := List.mem_filter.mpr ⟨he, by simp [hfalse]⟩
      simpa only [ThirdCases, onLine_relabelK_iff, twoLoopVP_relabel π hκ _ e.grad,
        vpChain_relabel π hκ _ e.grad, setC_relabel, light_relabel π hκ _ e.grad,
        single_relabel, unraised_relabel] using hE ⟨N, Nat.lt_succ_of_le hN⟩ e hmem
  obtain rfl | rfl : na = 0 ∨ na = 1 := by omega
  · exact rows Sigma.table Sigma.complete third_sigma_rows odd_sigma_rows C g hi hg
  · exact rows Gamma.table Gamma.complete third_gamma_rows odd_gamma_rows C g hi hg

end RowAudit

open scoped Classical

/-- The self-energy graphs with an open line only. -/
abbrev openSelf : Shares.Selection 1 0 := selSENoLoop

/-- The vertex graphs with an open line only. -/
abbrev openVertex : Shares.Selection 1 1 := selVNoLoop

/-- The two on-shell conditions of the open line at order `e ^ (2 * j)`. -/
abbrev openConditions (P : Params) (D : Ct) (j : ℕ) : Prop :=
  IsOnShellSelAt P (flavors P) D openSelf (flavors P).openLine j ∧
  IsChargeNormalizedSelAt P (flavors P) D openVertex (flavors P).openLine j

/-- The electron is a fixed point of the counterterm scheme. -/
private theorem fullConditions {P : Params} {D : Ct} (hd : through P D)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    IsOnShellAt P (flavors P) D (flavors P).openLine j ∧
    IsChargeNormalizedAt P (flavors P) D (flavors P).openLine j :=
  (hd.2 j hj hj').1 _ rfl

/-- Both conditions depend only on the electron and photon coefficients through level `j - 1`. -/
private theorem conditions_congr {P : Params} {D E : Ct} {j : ℕ}
    (h : QED.Numerical.Level.Agree D E j) (hd : openConditions P D j) :
    openConditions P E j := by
  obtain ⟨hs, hv⟩ := hd
  have hs' : IsShellZero P.m (fun ε p a b =>
      selfEnergySelPart {P with ε := ε} (flavors P) D openSelf (flavors P).openLine j p a b) := hs
  have hv' : IsChargeZero P.m (fun ε p μ =>
      familyVertex {P with ε := ε} (flavors P) D openVertex (2*j+1) p p μ) := hv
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

/-- The order-two conditions are the full conditions minus the one-polarization share. -/
theorem openConditions_remainder_two {P : Params} {D : Ct} {x : Allocation}
    (hp : Physical P) (hd : through P D) (hx : x.IsOnShell P D) :
    openConditions P (x.remainder D) 2 := by
  obtain ⟨hs, hv⟩ := fullConditions hd (j := 2) (by decide) (by decide)
  have h₁ := GradedProof.RPi4.leptonFlavors_sum_coeff P noHeavy hp.ha (fun i => i.elim0)
  have h₂ := GradedProof.RPi4.leptonFlavors_sum_coeff_mass P noHeavy hp.hb (fun i => i.elim0)
  apply conditions_congr _ (noLoop_onShell P (flavors P) D hp.hm h₁ h₂ hs hv hx.1.1)
  constructor
  · intro f k hk
    have hne : k ≠ 2 := by omega
    simp [Allocation.remainder, lineRemainder, levelTwoRemainder, Counterterms.withLevel, hne]
  · intro k hk
    have hne : k ≠ 2 := by omega
    simp [Allocation.remainder, lineRemainder, levelTwoRemainder, Counterterms.withLevel, hne]

/-- At order one there is no photon counterterm among the vertices. -/
private theorem noPhoton_of_order_one {na N : ℕ} {κ : Fin N → Wick.VertexKind}
    {C : Contraction 1 na κ} (hi : IsOnePI C) (hw : ∑ t, (κ t).order ≤ 2 + na)
    (h : na ≤ 1) (two : na = 1 → N ≠ 2) (t : Fin N) : κ t ≠ .photonCt := by
  intro ht
  have ht' : (κ t).order = 2 := by rw [ht]; rfl
  have hw' : N ≤ 1 + na := by
    have hsum := Finset.sum_le_sum (s := Finset.univ.erase t)
      (f := fun _ => 1) (g := fun s => (κ s).order) (fun s _ => one_le_order (κ s))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.cast_id] at hsum
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), ht'] at hw
    omega
  have hn : N = 1 := by
    have := t.isLt
    by_cases h' : na = 1
    · have := two h'
      omega
    · omega
  have hex := hi.1.1 0 0
  cases he : C.1.1 (.inl 0) with
  | inl i => exact hex (he.trans (congrArg Sum.inl (Subsingleton.elim i 0)))
  | inr v =>
      have heq : v.1 = t := Fin.ext (by have := v.1.isLt; have := t.isLt; omega)
      exact v.2 (heq ▸ ht)

/-- The low-order 1PI graphs have no closed fermion line and no photon counterterm. -/
private theorem open_of_order_one {na N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction 1 na κ) (g : Grading κ) (hi : IsOnePI C)
    (hg : gradedOrder κ g = 2 + na) (ha : na ≤ 1) : OnLine C := by
  have hk : ∑ t, (κ t).order ≤ 2 + na := by unfold gradedOrder at hg; omega
  obtain rfl | rfl : na = 0 ∨ na = 1 := by omega
  · intro t
    let v : Wick.FermionVertex κ := ⟨t, noPhoton_of_order_one hi hk (by decide) (by simp) t⟩
    obtain ⟨i, hv⟩ := Lepton.Proof.reaches_of_one_zero (by omega) C hi v
    exact ⟨v, rfl, (Subsingleton.elim i 0) ▸ hv⟩
  · have hN : N ≠ 2 := by
      rintro rfl
      obtain ⟨K, rfl⟩ := (contractionEquiv κ).surjective C
      exact Wick.not_isOnePI_of_fin_two κ hk K (isOnePI_contractionEquiv_iff.mp hi)
    intro t
    let v : Wick.FermionVertex κ := ⟨t, noPhoton_of_order_one hi hk (by decide) (fun _ => hN) t⟩
    obtain ⟨i, hv⟩ := GradedProof.reaches_of_one_one hk C hi v
    exact ⟨v, rfl, (Subsingleton.elim i 0) ▸ hv⟩

/-- At the first order, restricting to the open line leaves the entire 1PI sum. -/
private theorem selectedPart_order_one (P : Params) (D : Ct) {na : ℕ} (ha : na ≤ 1)
    (po pi : Fin 1 → Momentum) (q : Fin na → Momentum) (i j : Fin 1 → Fin 4) (μ : Fin na → Fin 4) :
    selectedPart P (flavors P) D 1 na (fun C _ => IsOnePI C ∧ OnLine C) (2+na) po pi q i j μ =
      onePIPart P (flavors P) D 1 na (2+na) po pi q i j μ := by
  unfold selectedPart onePIPart
  refine Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => ?_)
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.left, fun hi => ⟨hi, open_of_order_one C g hi (Finset.mem_filter.mp hg).2 ha⟩⟩

/-- The first-order conditions are inherited from the original counterterms. -/
theorem openConditions_remainder_one {P : Params} {D : Ct} {x : Allocation} (hd : through P D) :
    openConditions P (x.remainder D) 1 := by
  obtain ⟨hs, hv⟩ := fullConditions hd (j := 1) (by decide) (by decide)
  have hs' : IsShellZero P.m (fun ε p a b =>
      selfEnergyPart {P with ε := ε} (flavors P) D (flavors P).openLine 1 p a b) := hs
  have hv' : IsChargeZero P.m (fun ε p μ =>
      vertexPart {P with ε := ε} (flavors P) D (flavors P).openLine 1 p p μ) := hv
  apply conditions_congr (D := D)

  · constructor
    · intro f k hk
      have : k = 0 := by omega
      subst k
      simp [Allocation.remainder, lineRemainder, levelTwoRemainder, ThreeLoop.noLoopRemainder,
          Counterterms.withLevel]
    · intro k hk
      have : k = 0 := by omega
      subst k
      simp [Allocation.remainder, lineRemainder, levelTwoRemainder, ThreeLoop.noLoopRemainder,
          Counterterms.withLevel]
  · constructor
    · exact hs'.congr fun p a b => Eventually.of_forall fun ε => by
        simp only [selfEnergySelPart, selfEnergyPart, Matrix.of_apply]
        exact congrArg _ (selectedPart_order_one _ D (na :=
            0) (by decide) ![p] ![p] ![] ![a] ![b] ![]).symm
    · exact hv'.congr fun p μ => Eventually.of_forall fun ε => by
        ext a b
        simp only [familyVertex, vertexPart, Matrix.of_apply]
        exact congrArg _ (selectedPart_order_one _ D (na := 1) (by decide) (fun _ => p) (fun _ => p)
          (fun _ => p-p) (fun _ => a) (fun _ => b) (fun _ => μ)).symm

section RowValues

open QED.OrderNine.VertexReduction (part source level)

open QED.TwoLoop.ClassLimit

open scoped Classical

variable {N na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 na κ} {g : Grading κ}

variable {P : Params} {A B E : Ct} {K : ℕ → Prop}

/-- The model integrand is affine in the coefficients of the single raised vertex. -/
private theorem regulated_split (hs : SplitLevels K A B E) (hK : ¬ K 0) (h : SingleRaised K g)
    (pi : Fin 1 → Momentum) (q : Fin na → Momentum) (k : Line C → Momentum)
    (i j : Fin 1 → Fin 4) (μ : Fin na → Fin 4) :
    Graded.regulatedAmplitude P (flavors P) A C g pi q k i j μ =
      Graded.regulatedAmplitude P (flavors P) B C g pi q k i j μ +
        Graded.regulatedAmplitude P (flavors P) E C g pi q k i j μ := by
  obtain ⟨t₀, hk, ht, hu⟩ := h
  unfold Graded.regulatedAmplitude
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← mul_add]
  refine congrArg (_ * ·) ?_
  unfold Graded.contractionAmplitude
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  rw [← mul_add, ← add_mul, ← add_mul]
  congr 3
  let factor (X : Ct) := part P (flavors P) X φ g α β lor
    (psiMomentum₂ C pi k) (photonMomentum₂ C q k)
  change (∏ t, factor A t) = (∏ t, factor B t) + (∏ t, factor E t)
  have hz (t : Fin N) (hne : t ≠ t₀.1) (hc : κ t ≠ .gauge) : g ⟨t, hc⟩ = 0 :=
    hu _ fun e => hne (congrArg Subtype.val e)
  have hB : ∀ t ∈ Finset.univ.erase t₀.1, factor B t = factor A t :=
    fun t hm => part_congr hs.photonB φ α β lor _ _ t fun hc _ f => by
      rw [hz t (Finset.ne_of_mem_erase hm) hc]
      exact hs.keep f 0 hK
  have hE : ∀ t ∈ Finset.univ.erase t₀.1, factor E t = factor A t :=
    fun t hm => part_congr hs.photonE φ α β lor _ _ t fun hc _ f => by
      rw [hz t (Finset.ne_of_mem_erase hm) hc]
      exact hs.zero f
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀.1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀.1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀.1), Finset.prod_congr rfl hB,
    Finset.prod_congr rfl hE, ← add_mul]
  refine congrArg (· * _) ?_
  obtain ⟨a, b, c⟩ := hs.add (source (flavors P) φ t₀.1) _ ht
  unfold factor part
  dsimp only
  simp only [level, dite_eq_right t₀.2, Subtype.coe_eta, a, b, c]
  unfold Wick.vertexFactor
  split
  · exact absurd (by assumption) t₀.2
  · push_cast
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · exact absurd (by assumption) hk

/-- Splitting positive electron levels preserves flavour agreement at level zero. -/
private theorem split_uniform_zero (hs : SplitLevels K A B E) (hK : ¬ K 0)
    (hA : PowerCounting.Uniform (flavors P) A 1) :
    PowerCounting.Uniform (flavors P) B 1 ∧ PowerCounting.Uniform (flavors P) E 1 := by
  have transport (D : Ct) (hD : ∀ f, D.d₁ f 0 = A.d₁ f 0 ∧ D.d₂ f 0 = A.d₂ f 0 ∧
      D.dm f 0 = A.dm f 0) : PowerCounting.Uniform (flavors P) D 1 := by
    intro f k hk
    have : k = 0 := by omega
    subst k
    obtain ⟨a, b, c⟩ := hD f
    obtain ⟨a', b', c'⟩ := hD (flavors P).openLine
    rw [a, b, c, a', b', c']
    exact hA f 0 (by decide)
  exact ⟨transport B fun f => hs.keep f 0 hK, transport E hs.zero⟩

variable (po pi : Fin 1 → Momentum) (q : Fin na → Momentum)

variable (i j : Fin 1 → Fin 4) (μ : Fin na → Fin 4)

/-- The value of one graph. -/
private abbrev rowValue (P : Params) (D : Ct) (C : Contraction 1 na κ) (g : Grading κ) :=
  Graded.contractionValue P (flavors P) D C g po pi q i j μ

/-- At orders six and seven, the positive-prescription integral preserves the split. -/
private theorem row_split (hp : Regulated P) (hε : 0 < P.ε)
    (hi : IsOnePI C) (hg : gradedOrder κ g = 6 + na) (hn : na ≤ 1)
    (hs : SplitLevels K A B E) (hK : ¬ K 0) (hA : PowerCounting.Uniform (flavors P) A 1)
    (h : SingleRaised K g) :
    rowValue po pi q i j μ P A C g = rowValue po pi q i j μ P B C g +
      rowValue po pi q i j μ P E C g := by
  have hint (X : Ct) (hx : PowerCounting.Uniform (flavors P) X 1) :=
    PowerCounting.regularity P (flavors P) X g pi q i j μ po
      (.of_one hi (by omega))
      (PowerCounting.sufficient (flavors P) X hx hi (.inl ⟨by decide, by omega⟩))
      (PowerCounting.moments hp.ha hp.hb) hε
  obtain ⟨hB, hE⟩ := split_uniform_zero hs hK hA
  simp only [rowValue, Graded.contractionValue, mul_add, regulated_split hs hK h]
  exact jointEnergyFirstIntegral_add (jointEnergyFirstIntegrable_const_mul _ (hint B hB))
    (jointEnergyFirstIntegrable_const_mul _ (hint E hE))

/-- Agreement at the electron levels read by the graph and at all photon levels suffices. -/
private theorem row_agree (h₃ : A.d₃ = B.d₃)
    (h : ∀ t : CtVertex κ, κ t.1 ≠ .photonCt → ∀ f,
      A.d₁ f (g t) = B.d₁ f (g t) ∧ A.d₂ f (g t) = B.d₂ f (g t) ∧ A.dm f (g t) = B.dm f (g t)) :
    rowValue po pi q i j μ P A C g = rowValue po pi q i j μ P B C g := by
  have hr (φ : Graded.Flavoring Fields κ) (k : Line C → Momentum) :
      Graded.contractionAmplitude P (flavors P) A C φ g pi q k i j μ =
        Graded.contractionAmplitude P (flavors P) B C φ g pi q k i j μ := by
    unfold Graded.contractionAmplitude
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun lor _ => ?_
    congr 3
    exact Finset.prod_congr rfl fun t _ => part_congr h₃ φ α β lor _ _ t fun hc hp f => h ⟨t,
        hc⟩ hp f
  simp only [rowValue, Graded.contractionValue, Graded.regulatedAmplitude, hr]

/-- A graph with no counterterm affected by the split is unchanged. -/
private theorem row_keep (hs : SplitLevels K A B E) (h : Unraised K g) :
    rowValue po pi q i j μ P A C g = rowValue po pi q i j μ P B C g := by
  symm
  exact row_agree po pi q i j μ hs.photonB fun t ht f => hs.keep f (g t) (h t ht)

end RowValues

section LightByLight

open QED.ChainProof.SetDNest

open QED.ChainProof.SetDWard (sd_modelRemainder_regulator_limit_zero)

open QED.GradedProof.RPi4

/-- At zero transfer the momentum factor in the light-by-light Ward formula vanishes. -/
private theorem light_entry_zero {P : Params} {D : Ct} (hp : Physical P) (hd : through P D)
    (p : Momentum) (hs : Minkowski.dot p p = -P.m ^ 2) (μ i j : Fin 4) :
    Tendsto (fun ε : ℝ => Graded.familyVertex {P with ε := ε} (flavors P) D
      (fun C _ => IsOnePI C ∧ ThreeLoop.IsSetD C) 7 p p μ i j) (𝓝[>] 0) (𝓝 0) := by
  have hmass (f : Fields) : 0 < (flavors P).mass f := hp.hm.trans_le
    (le_leptonFlavors_mass P noHeavy hp.h₁ hp.h₂ (fun k => k.elim0) (fun k => k.elim0) (fun k =>
        k.elim0) f)
  have hlim := sd_modelRemainder_regulator_limit_zero P (flavors P) p p (sdRaisedDirection μ) i j
    hp.hm hp.hγ hp.hL.le hmass hs hs (by rw [sub_self, Minkowski.dot_eq]; simp)
  have hlim := hlim.const_mul (-(1 / Complex.I))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with ε hε
  let Q : Params := {P with ε := ε}
  have hH : ChainProof.SetALink.IntHypA Q (flavors P) D leptonRep :=
    ⟨hε, leptonRep_idem,
      leptonFlavors_blockPV₁ P noHeavy hp.ha (fun k => k.elim0),
      leptonFlavors_blockPV₂ P noHeavy hp.hb (fun k => k.elim0), fun f => hd.1 f 0 (by decide)⟩
  have hW := sd_summedWard_regulated Q (flavors P) D leptonRep hH p p i j μ
  simp only [sub_self, Minkowski.lower, Pi.zero_apply, mul_zero, Complex.ofReal_zero,
    zero_mul, Finset.sum_const_zero, neg_zero, zero_add] at hW
  simp only [ChainProof.SetDPauli.familyVertex_setD_eq_classes, Matrix.of_apply,
    ChainProof.SetDPauli.fermionSign_repSD, Int.cast_neg, Int.cast_one, neg_one_mul,
    Finset.sum_neg_distrib]
  rw [mul_neg, ← neg_mul]
  congr 1
  simpa only [sub_self] using hW.symm

/-- The six light-by-light graphs have zero on-shell charge at zero transfer. -/
private theorem light_charge_zero {P : Params} {D : Ct} (hp : Physical P) (hd : through P D) :
    IsChargeZero P.m (fun ε p μ =>
      Graded.familyVertex {P with ε := ε} (flavors P) D (fun C _ => IsOnePI C ∧
          ThreeLoop.IsSetD C) 7 p p μ) := by
  intro p hs _ μ u w _ _
  simp only [Matrix.mulVec, dotProduct]
  have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
    ((tendsto_finsetSum Finset.univ fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      (light_entry_zero hp hd p hs μ i j).mul_const (u j)).const_mul (w i))
  simpa only [zero_mul, mul_zero, Finset.sum_const_zero] using h

end LightByLight

section ThirdOrder

variable {N na : ℕ} {κ : Fin N → Wick.VertexKind}

variable (po pi : Fin 1 → Momentum) (q : Fin na → Momentum)

variable (i j : Fin 1 → Fin 4) (μ : Fin na → Fin 4)

/-- The counterterms `D` with the electron counterterms `u` at level `2`. -/
private abbrev replaceTwo (D : Ct) (u : Triple) := D.withLevel 2 (fun _ => u) (D.d₃ 2)

/-- For a tree, replacing level two reads the same entries in the original and shifted data. -/
private theorem row_replaceTwo {P : Params} {X Y : Ct} {C : Contraction 1 na κ} {g : Grading κ}
    (h₃ : X.d₃ = Y.d₃) (h₀ : ∀ f, X.d₁ f 0 = Y.d₁ f 0 ∧ X.d₂ f 0 = Y.d₂ f 0 ∧
      X.dm f 0 = Y.dm f 0) (hk : ∀ t, g t = 0 ∨ g t = 2) (u : Triple) :
    rowValue po pi q i j μ P (replaceTwo X u) C g = rowValue po pi q i j μ P (replaceTwo Y u) C g :=
        by
  refine row_agree po pi q i j μ
    (((split_levelTwo X u).photonE.trans h₃).trans (split_levelTwo Y u).photonE.symm) ?_
  intro t _ f
  rcases hk t with h | h
  · simpa [replaceTwo, Counterterms.withLevel, h] using h₀ f
  · simp [replaceTwo, Counterterms.withLevel, h]

/-- Allocate the value of an even row to its families with the corresponding coefficients. -/
private theorem third_row {P : Params} {D : Ct} (x : Allocation) {C : Contraction 1 na κ}
    {g : Grading κ} (hp : Regulated P) (hε : 0 < P.ε) (hi : IsOnePI C) (ho : gradedOrder κ g = 6+na)
    (hn : na ≤ 1) (hu : PowerCounting.Uniform (flavors P) D 1) (h : ThirdCases C g) :
    rowValue po pi q i j μ P D C g =
      (if OnLine C then rowValue po pi q i j μ P (x.remainder D) C g else 0) +
      (if twoLoopVP C ∨ N =
          1 then rowValue po pi q i j μ P (replaceTwo D x.twoLoopPolarization) C g else 0) +
      (if vpChain C ∨ N =
          1 then rowValue po pi q i j μ P (replaceTwo D x.polarizationChain) C g else 0) +
      (if Shares.HasSetC C g ∨ N =
          1 then rowValue po pi q i j μ P (Shares.withLineShares D x.polarization x.dressedLine) C g
              else 0) +
      (if light C then rowValue po pi q i j μ P D C g else 0) := by
  let X := lineRemainder D x.polarization x.dressedLine
  let Y := levelTwoRemainder X x.twoLoopPolarization
  let v := fun Z : Ct => rowValue po pi q i j μ P Z C g
  have hL : SplitLevels changed D X (Shares.withLineShares D x.polarization x.dressedLine) :=
      split_lines D x.polarization x.dressedLine
  have hA : SplitLevels (· = 2) X Y (replaceTwo X x.twoLoopPolarization) :=
      split_levelTwo X x.twoLoopPolarization
  have hC : SplitLevels (· = 2) Y (x.remainder D) (replaceTwo Y x.polarizationChain) :=
      split_levelTwo Y x.polarizationChain
  have hU₀ : ¬ changed 0 := by decide
  have h₂ : (0 : ℕ) ≠ 2 := by decide
  have hX := (split_uniform_zero hL hU₀ hu).1
  have hY := (split_uniform_zero hA h₂ hX).1
  have splitLine (h : SingleRaised changed g) : v D = v X +
      v (Shares.withLineShares D x.polarization x.dressedLine) :=
    row_split po pi q i j μ hp hε hi ho hn hL hU₀ hu h
  have keepTwo (h : Unraised (· = 2) g) : v X = v (x.remainder D) :=
    (row_keep po pi q i j μ hA h).trans (row_keep po pi q i j μ hC h)
  rcases h with ⟨ht, hopen, hlight, hraise⟩ | ⟨ht, hcases⟩
  · have hl : SingleRaised changed g := by
      obtain ⟨t, hkind, hgrade, hk⟩ := hraise
      exact ⟨t, hkind, Or.inr hgrade, hk⟩
    have hlevels : ∀ t, g t = 0 ∨ g t = 2 := by
      obtain ⟨u, _, hg, hk⟩ := hraise
      intro t
      by_cases he : t = u
      · exact Or.inr (he ▸ hg)
      · exact Or.inl (hk t he)
    have hDX : ∀ f, X.d₁ f 0 = D.d₁ f 0 ∧ X.d₂ f 0 = D.d₂ f 0 ∧ X.dm f 0 = D.dm f 0 :=
      fun f => hL.keep f 0 hU₀
    have hDY (f : Fields) : Y.d₁ f 0 = D.d₁ f 0 ∧ Y.d₂ f 0 = D.d₂ f 0 ∧ Y.dm f 0 = D.dm f 0 := by
      obtain ⟨a, b, c⟩ := hA.keep f 0 h₂
      rw [a, b, c]
      exact hDX f
    have ea : v (replaceTwo X x.twoLoopPolarization) = v (replaceTwo D x.twoLoopPolarization) :=
      row_replaceTwo po pi q i j μ hL.photonB hDX hlevels x.twoLoopPolarization
    have ec : v (replaceTwo Y x.polarizationChain) = v (replaceTwo D x.polarizationChain) :=
      row_replaceTwo po pi q i j μ (hA.photonB.trans hL.photonB) hDY hlevels x.polarizationChain
    have h₁ := splitLine hl
    have h₂' : v X = v Y + v (replaceTwo X x.twoLoopPolarization) :=
        row_split po pi q i j μ hp hε hi ho hn hA h₂ hX hraise
    have h₃ : v Y = v (x.remainder D) + v (replaceTwo Y x.polarizationChain) :=
        row_split po pi q i j μ hp hε hi ho hn hC h₂ hY hraise
    rw [h₂', h₃, ea, ec] at h₁
    simpa [ht, hopen, hlight, v, add_assoc, add_left_comm, add_comm] using h₁
  · rcases hcases with ⟨hopen, hvp, hchain, hlight, hover⟩ | ⟨hopen, hk, hfamily⟩
    · rcases hover with ⟨hset, hraise⟩ | ⟨hset, hk⟩
      · obtain ⟨t, hkind, hgrade, hrest⟩ := hraise
        have hv : Unraised (· = 2) g := by
          intro u _ h
          by_cases h' : u = t
          · rw [h', hgrade] at h
            omega
          · rw [hrest u h'] at h
            omega
        have hs := splitLine ⟨t, hkind, Or.inl hgrade, hrest⟩
        rw [keepTwo hv] at hs
        simpa [ht, hopen, hvp, hchain, hlight, hset, v] using hs
      · have hs := (row_keep po pi q i j μ hL hk).trans (keepTwo fun t ht h => hk t ht (Or.inr h))
        simpa [ht, hopen, hvp, hchain, hlight, hset, v] using hs
    · have htwo (u : Triple) : v D = v (replaceTwo D u) :=
        row_agree po pi q i j μ (split_levelTwo D u).photonE.symm fun t ht f => by
          have hne : g t ≠ 2 := fun h => hk t ht (.inr h)
          simp [replaceTwo, Counterterms.withLevel, hne]
      have hline : v D = v (Shares.withLineShares D x.polarization x.dressedLine) :=
        row_agree po pi q i j μ hL.photonE.symm fun t ht f => by
          obtain ⟨h₁, h₂⟩ := not_or.mp (hk t ht)
          simp [Shares.withLineShares, Counterterms.withLevel, h₁, h₂]
      rcases hfamily with ⟨ha, hc, hs, hl⟩ | ⟨hc, ha, hs, hl⟩ | ⟨hs, ha, hc, hl⟩ | ⟨hl, ha, hc, hs⟩
      · simpa [ht, hopen, ha, hc, hs, hl, v] using htwo x.twoLoopPolarization
      · simpa [ht, hopen, ha, hc, hs, hl, v] using htwo x.polarizationChain
      · simpa [ht, hopen, ha, hc, hs, hl, v] using hline
      · simp [ht, hopen, ha, hc, hs, hl]

/-- The graphs with a closed cycle of odd length. -/
private abbrev oddSelection : Shares.Selection 1 na := fun C _ => IsOnePI C ∧
    CyclePilot.HasOddCycle C

/-- The odd-loop terms vanish before the prescription limit. -/
private theorem odd_selected_zero (P : Params) (D : Ct) (K : ℕ)
    (hmom : ∑ a, po a = ∑ a, pi a + ∑ b, q b) :
    selectedPart P (flavors P) D 1 na oddSelection K po pi q i j μ = 0 := by
  unfold selectedPart
  refine Finset.sum_eq_zero fun n _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun κ _ =>
    Finset.sum_eq_zero fun g _ => ?_)
  refine (Finset.sum_congr ?_ fun _ _ => rfl).trans
    (CyclePilot.sum_furry_revOne P (flavors P) D g po pi q hmom i j μ)
  ext C
  simp only [Finset.mem_filter, oddSelection]

/-- The graphs for the share of the fourth-order vacuum polarization. -/
private abbrev vpSelection : Shares.Selection 1 na := fun {N _} C _ =>
  IsOnePI C ∧ (twoLoopVP C ∨ N = 1)

/-- The graphs for the share of two vacuum polarizations. -/
private abbrev chainSelection : Shares.Selection 1 na := fun {N _} C _ =>
  IsOnePI C ∧ (vpChain C ∨ N = 1)

/-- The graphs for the share of group III. -/
private abbrev lineSelection : Shares.Selection 1 na := fun {N _} C g =>
  IsOnePI C ∧ (Shares.HasSetC C g ∨ N = 1)

/-- The light-by-light graphs. -/
private abbrev lightSelection : Shares.Selection 1 na := fun C _ => IsOnePI C ∧ light C

/-- The full third-order sum is the remainder plus the three shares and the light-by-light sum. -/
private theorem third_selected {P : Params} {D : Ct} (x : Allocation) (hp : Regulated P)
    (hε : 0 < P.ε) (hn : na ≤ 1) (hu : PowerCounting.Uniform (flavors P) D 1)
    (hmom : ∑ a, po a = ∑ a, pi a + ∑ b, q b) :
    onePIPart P (flavors P) D 1 na (6+na) po pi q i j μ =
      selectedPart P (flavors P) (x.remainder D) 1 na (fun C _ => IsOnePI C ∧
          OnLine C) (6+na) po pi q i j μ +
      selectedPart P (flavors P) (replaceTwo D x.twoLoopPolarization) 1 na vpSelection (6+na) po pi
          q i j μ +
      selectedPart P (flavors P) (replaceTwo D x.polarizationChain) 1 na chainSelection (6+na) po pi
          q i j μ +
      selectedPart P (flavors P) (Shares.withLineShares D x.polarization x.dressedLine) 1 na
          lineSelection (6+na) po pi q i j μ +
      selectedPart P (flavors P) D 1 na lightSelection (6+na) po pi q i j μ := by
  refine Eq.trans ?_ (add_zero _)
  rw [← odd_selected_zero po pi q i j μ P D (6+na) hmom]
  unfold onePIPart selectedPart
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun n _ => congrArg _ (Finset.sum_congr rfl fun κ _ =>
    Finset.sum_congr rfl fun g hg => ?_)
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hi : IsOnePI C
  · have hc := third_cases C g hi (Finset.mem_filter.mp hg).2 hn
    by_cases ho : CyclePilot.HasOddCycle C
    · obtain ⟨hN, hO, hA, hC, hS, hL⟩ := hc.1 ho
      simp [vpSelection, chainSelection, lineSelection, lightSelection, oddSelection,
        hi, ho, hN, hO, hA, hC, hS, hL]
    · have weighted (s : Prop) [Decidable s] (z : ℂ) :
          (if s then (fermionSign C : ℂ) * z else 0) = (fermionSign C : ℂ) * (if s then z else 0) :=
              by
          by_cases h : s <;> simp [h]
      simp only [vpSelection, chainSelection, lineSelection, lightSelection, oddSelection,
        hi, true_and, ho, ite_false, ite_true, add_zero, weighted, ← mul_add]
      exact congrArg _ (third_row po pi q i j μ x hp hε hi (Finset.mem_filter.mp hg).2 hn hu (hc.2
          ho))
  · simp [vpSelection, chainSelection, lineSelection, lightSelection, oddSelection, hi]

end ThirdOrder

section ShellConditions

/-- All self-energy graphs. -/
private abbrev fullSelf : Shares.Selection 1 0 := fun C _ => IsOnePI C

/-- All vertex graphs. -/
private abbrev fullVertex : Shares.Selection 1 1 := fun C _ => IsOnePI C

/-- The self-energy of order `e⁶` from a selection of graphs. -/
private abbrev selfJet (P : Params) (D : Ct) (S : Shares.Selection 1 0)
    (ε : ℝ) (p : Momentum) (i j : Fin 4) :=
  Graded.selfEnergySelPart {P with ε := ε} (flavors P) D S (flavors P).openLine 3 p i j

/-- The vertex of order `e⁷` from a selection of graphs. -/
private abbrev vertexJet (P : Params) (D : Ct) (S : Shares.Selection 1 1)
    (ε : ℝ) (p : Momentum) (μ : Fin 4) :=
  Graded.familyVertex {P with ε := ε} (flavors P) D S 7 p p μ

/-- The regulated self-energy split reads the order-three shell functions. -/
private theorem selfJet_split {P : Params} {D : Ct} (x : Allocation) (hp : Regulated P)
    (hd : through P D) {ε : ℝ} (hε : 0 < ε) (p : Momentum) (i j : Fin 4) :
    selfJet P D fullSelf ε p i j = selfJet P (x.remainder D) openSelf ε p i j +
      selfJet P (replaceTwo D x.twoLoopPolarization) vpSelection ε p i j +
      selfJet P (replaceTwo D x.polarizationChain) chainSelection ε p i j +
      selfJet P (Shares.withLineShares D x.polarization x.dressedLine) lineSelection ε p i j := by
  let Q := {P with ε := ε}
  have hQ : Regulated Q := ⟨hp.he, hp.hm, hp.hγ, hp.hΛ, hp.h₁, hp.h₂, hp.ha, hp.hb⟩
  have hu : PowerCounting.Uniform (flavors Q) D 1 := fun f n hn =>
    PowerCounting.uniform hd (flavors P) f n (by omega)
  have h := third_selected (na := 0) (D :=
      D) ![p] ![p] ![] ![i] ![j] ![] x hQ hε (by decide) hu (by simp)
  have hz : selectedPart Q (flavors Q) D 1 0 lightSelection 6 ![p] ![p] ![] ![i] ![j] ![] = 0 := by
    simp [selectedPart, lightSelection, light]
  simp only [hz, add_zero] at h
  simp only [selfJet, Graded.selfEnergySelPart, Matrix.of_apply]
  change (1 / Complex.I) * onePIPart Q (flavors Q) D 1 0 6 ![p] ![p] ![] ![i] ![j] ![] = _
  rw [h]
  simp only [mul_add]
  rfl

/-- The regulated charge split reads all three shares and the light-by-light vertex. -/
private theorem vertexJet_split {P : Params} {D : Ct} (x : Allocation) (hp : Regulated P)
    (hd : through P D) {ε : ℝ} (hε : 0 < ε) (p : Momentum) (μ : Fin 4) :
    vertexJet P D fullVertex ε p μ = vertexJet P (x.remainder D) openVertex ε p μ +
      vertexJet P (replaceTwo D x.twoLoopPolarization) vpSelection ε p μ +
      vertexJet P (replaceTwo D x.polarizationChain) chainSelection ε p μ +
      vertexJet P (Shares.withLineShares D x.polarization x.dressedLine) lineSelection ε p μ +
      vertexJet P D lightSelection ε p μ := by
  ext i j
  let Q := {P with ε := ε}
  have hQ : Regulated Q := ⟨hp.he, hp.hm, hp.hγ, hp.hΛ, hp.h₁, hp.h₂, hp.ha, hp.hb⟩
  have hu : PowerCounting.Uniform (flavors Q) D 1 := fun f n hn =>
    PowerCounting.uniform hd (flavors P) f n (by omega)
  have h := third_selected (na := 1) (D := D) (fun _ => p) (fun _ => p) (fun _ => p-p)
    (fun _ => i) (fun _ => j) (fun _ => μ) x hQ hε (by decide) hu (by simp)
  simp only [vertexJet, Graded.familyVertex, Matrix.of_apply, Matrix.add_apply]
  change (1 / Complex.I) * onePIPart Q (flavors Q) D 1 1 7 (fun _ => p) (fun _ => p)
    (fun _ => p-p) (fun _ => i) (fun _ => j) (fun _ => μ) = _
  rw [h]
  simp only [mul_add]
  rfl

/-- Subtract the three normalized shares and the vanishing light-by-light charge. -/
theorem openConditions_remainder_three {P : Params} {D : Ct} {x : Allocation}
    (hp : Physical P) (hd : through P D) (hx : x.IsOnShell P D) :
    openConditions P (x.remainder D) 3 := by
  obtain ⟨hs, hv⟩ := fullConditions hd (j := 3) (by decide) le_rfl
  obtain ⟨_, hsL, hvL⟩ := hx.1
  obtain ⟨hsA, hvA⟩ := hx.2.1
  obtain ⟨hsC, hvC⟩ := hx.2.2
  have hS : IsShellZero P.m (selfJet P D fullSelf) := hs
  have hV : IsChargeZero P.m (vertexJet P D fullVertex) := hv
  have hSA : IsShellZero P.m (selfJet P (replaceTwo D x.twoLoopPolarization) vpSelection) := hsA
  have hSC : IsShellZero P.m (selfJet P (replaceTwo D x.polarizationChain) chainSelection) := hsC
  have hSL : IsShellZero P.m (selfJet P (Shares.withLineShares D x.polarization x.dressedLine)
      lineSelection) := hsL
  have hVA : IsChargeZero P.m (vertexJet P (replaceTwo D x.twoLoopPolarization) vpSelection) := hvA
  have hVC : IsChargeZero P.m (vertexJet P (replaceTwo D x.polarizationChain) chainSelection) := hvC
  have hVL : IsChargeZero P.m (vertexJet P (Shares.withLineShares D x.polarization x.dressedLine)
      lineSelection) := hvL
  have hLight : IsChargeZero P.m (vertexJet P D lightSelection) := light_charge_zero hp hd
  constructor
  · refine (((hS.sub hp.hm hSA).sub hp.hm hSC).sub hp.hm hSL).congr fun p i j => ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with ε hε
    rw [selfJet_split x hp.toRegulated hd hε]
    abel
  · refine ((((hV.sub hVA).sub hVC).sub hVL).sub hLight).congr fun p μ => ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with ε hε
    rw [vertexJet_split x hp.toRegulated hd hε]
    abel

/-- **The rest of the counterterms satisfies the conditions of the open line.** -/
theorem isOpenLineOnShell_remainder {P : Params} {D : Ct} {x : Allocation} (hp : Physical P)
    (hd : through P D) (hx : x.IsOnShell P D) : IsOpenLineOnShell P (x.remainder D) := by
  intro j h₁ h₂
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact openConditions_remainder_one hd
  · exact openConditions_remainder_two hp hd hx
  · exact openConditions_remainder_three hp hd hx

end ShellConditions

end

end QED.FourLoop.GroupV

end
