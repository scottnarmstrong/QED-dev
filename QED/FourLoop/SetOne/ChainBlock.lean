/-
Portions adapted from QED/TotalProof/SetBPauliLimit.lean.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QED.FourLoop.SetOne.ChainProjection
public import QED.FourLoop.Roster.WickEight
public import QED.GradedProof.X2Bridge
import QED.ChainProof.SetCLinkShareTree
import QED.LeptonProof.EmbedRelabel

/-!
# The chain as a conditional block of the actual order-nine vertex

The argument extracts the required level-zero photon condition from the
original graded model. The fixed-regulator obligations are discharged in TripleRoute.lean.
No existence assumption about the new level of counterterms is needed
until blocks are combined to assert the result for the full vertex.
-/

@[expose] public section
open QED.WickModel (Params IsOnePI)
open QED.OrderNine QED.ChainProof QED.GradedProof.X2
namespace QED.ChainPilot
open Words

noncomputable def triple : Amplitude := fun P D p' p ε =>
  Graded.familyVertex { P with ε } (flavors P) D
    (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 3 C) 9 p' p

theorem triple_eq (P : Params) (D : Ct) (p' p : Momentum) (ε : ℝ) :
    triple P D p' p ε =
      VPChain.vertexChain 3 { hmParams P D with ε } (chainFlavors (hmParams P D)) p' p := by
  let X := hmParams P D
  let Q : Params := { X with ε }
  let e := Lepton.Proof.leptonFlavorsZeroEquiv
  have hmass : ∀ f, (chainFlavors X).mass (e f) = (flavors P).mass f := by
    rintro (i | ⟨j,_⟩)
    · rfl
    · exact j.elim0
  have hcoeff : ∀ f, (chainFlavors X).coeff (e f) = (flavors P).coeff f := by
    rintro (i | ⟨j,_⟩)
    · rfl
    · exact j.elim0
  unfold triple
  rw [SetCLink.familyVertex_params_congr (P := { P with ε }) (Q := Q) rfl rfl rfl rfl
    (flavors P) D (fun C _ => IsOnePI C ∧ VPChain.IsVPChain 3 C) 9]
  change Graded.familyVertex Q (flavors P) D _ (2*3+3) p' p = VPChain.vertexChain 3 Q
    (chainFlavors X) p' p
  funext μ
  rw [graded_chain_eq 3 Q _ D rfl,vertex_eq Eight.table,vertex_eq Eight.table]
  simp only [Lepton.Proof.contractionValue₂_relabel (Φ := flavors P) (Ψ := chainFlavors X)
    e rfl Q hmass hcoeff]

theorem admissible {P : Params} {D : Ct} (hd : through P D) (he : P.e ≠ 0) (hm : 0 < P.m)
    (hγ : 0 < P.mγ) (hL : 0 < P.Λ) (h₁ : P.m < P.M₁) (h₂ : P.m < P.M₂)
    (ha : 1 + P.c₁ + P.c₂ = 0)
    (hb : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0)
    (hc : P.mγ < P.Λ) (ht : P.mγ < 2*P.m) : ChainAdmissible (hmParams P D) := by
  let H : Fin 0 → Lepton.HeavyLepton := Fin.elim0
  have h2 : Graded.IsRenormalizedThrough P (flavors P) D Graded.leptonRep 2 := by
    exact ⟨fun f k hk => hd.1 f k (by omega),fun j hj hj' => hd.2 j hj (by omega)⟩
  have hph := (hm_conditions P H D hm hγ hL h2).2.2
  exact ⟨hm,hγ,hL,h₁,h₂,ha,hb,he,hc,ht,
    (Lepton.Proof.isPhotonOnShell_leptonFlavors_zero_iff' (hmParams P D) H hm h₁ h₂ ha hb).1 hph⟩

/-- Fixed-regulator interface proved in TripleRoute.lean. -/
def TripleLaws : Prop := ∀ P, ChainAdmissible P → Laws Eight.table P

theorem block_of_laws (law : TripleLaws) : Block triple (moment 3) := by
  intro P he hm η hη
  obtain ⟨R,δ,hδ,L,h⟩ := conditional_moment Eight.table law η hη
  refine ⟨R*P.m,?_⟩
  intro M₁ M₂ a b h₁ h₂ h₁' h₂' ha hb
  refine ⟨min (δ*P.m) (2*P.m),lt_min (mul_pos hδ hm) (by positivity),max (L*P.m) (2*P.m),?_⟩
  intro mγ Λ hγ hL hγ' hL' D hd
  rw [lt_min_iff] at hγ'
  rw [max_lt_iff] at hL'
  let X := { P with M₁,M₂,c₁ := a,c₂ := b,mγ,Λ }
  have hA := admissible (P := X) hd he hm hγ hL h₁ h₂ ha hb (hγ'.2.trans hL'.2) hγ'.2
  obtain ⟨Q,hQ,hpair⟩ := h _ hA ((lt_div_iff₀ hm).mpr h₁') ((lt_div_iff₀ hm).mpr h₂')
    ((div_lt_iff₀ hm).mpr hγ'.1) ((lt_div_iff₀ hm).mpr hL'.1)
  refine ⟨Q,hQ,fun p' p hp => ?_⟩
  obtain ⟨V,F,hV,hF,hv⟩ := hpair p' p hp
  rw [scaled_three] at hv
  refine ⟨V,F,?_,hF,hv⟩
  intro μ i j
  simp only [triple_eq]
  exact hV μ i j

theorem eight_conditional (law : TripleLaws) :
    ∃ A : ℝ, Block triple A ∧ 0.0008768658588899899 < A ∧ A < 0.0008768658588899911 :=
  ⟨moment 3,block_of_laws law,eight_bounds⟩

end QED.ChainPilot
end
