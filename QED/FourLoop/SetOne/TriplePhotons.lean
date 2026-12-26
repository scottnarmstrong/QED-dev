/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TripleFlow
public import QED.FourLoop.SetOne.TripleIndices

/-!
# The photon line and counterterm factors

The two slots at a counterterm carry opposite momenta. Commutativity
and evenness of the fixed two-slot rule handle both orders.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
namespace QED.ChainPilot.Spectral
noncomputable section

open QED.ChainPilot.Words QED.ChainProof.Enum QED.TwoLoop.Routing QED.TwoLoop.Relabel
open scoped QED.TwoLoop.Enumeration

namespace Path

variable {N n d : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape n d}

variable {X : Data C n d}
namespace Valid
variable (h : Valid X S)
include h

theorem at_ct (p' p : Vec) (ℓ : Fin (n+1) → Vec) (i : Fin 3) (b : Bool) :
    photonMomentum₂ C (fun _ => p'-p) (h.mom p' p ℓ) (X.a (.inr (i,b))) =
      if b then -(ℓ 0) else ℓ 0 := by
  classical
  unfold photonMomentum₂
  rw [h.sum_g,Fin.sum_univ_four,Fin.sum_univ_one]
  simp only [h.probe,h.src,h.dst,h.mom_g,Sum.inr.injEq,h.slots.1.eq_iff,Sum.inl_ne_inr,
    ite_false,zero_add]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> cases b <;>
    simp [pG,start,finish]

theorem ct_pair (t : Fin d) :
    let l := X.a (.inr (S.ct t,false))
    let r := X.a (.inr (S.ct t,true))
    let s := pc κ (X.z t) 0 (by rw [h.kind]; rfl)
    let w := pc κ (X.z t) 1 (by rw [h.kind]; rfl)
    (s = l ∧ w = r) ∨ (s = r ∧ w = l) := by
  have e : X.a (.inr (S.ct t,true)) ≠ X.a (.inr (S.ct t,false)) := by
    intro he
    simpa using h.slots.1 he
  obtain ⟨h0,h1⟩ := ct_vals ((congrArg κ (h.attachCt t false)).trans (h.kind t))
    ((h.attachCt t true).trans (h.attachCt t false).symm) e
  by_cases he : (X.a (.inr (S.ct t,false))).2.val = 0
  · exact .inl ⟨ps_ext (h.attachCt t false).symm he.symm,ps_ext (h.attachCt t true).symm
      (show 1 = _ by omega)⟩
  · exact .inr ⟨ps_ext (h.attachCt t true).symm (show 0 = _ by omega),
      ps_ext (h.attachCt t false).symm (show 1 = _ by omega)⟩

theorem ct_rule (P : Params) (p' p : Vec) (ℓ : Fin (n+1) → Vec)
    (α β : Wick.FermionVertex κ → Index) (μ u v : Index) (a : Assign) (t : Fin d) :
    Wick.vertexFactor P.e P.δ₁ P.δ₂ P.δm P.δ₃ P.m α β (h.L μ u v a)
      (psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ))
      (photonMomentum₂ C (fun _ => p'-p) (h.mom p' p ℓ)) (X.z t) =
      photonCtFactor P.δ₃ (ℓ 0) (a (S.ct t)).1 (a (S.ct t)).2 := by
  rw [vertexFactor_eq_of_photonCt _ _ _ _ _ _ _ _ _ _ _ (h.kind t)]
  let s := pc κ (X.z t) 0 (by rw [h.kind]; rfl)
  let w := pc κ (X.z t) 1 (by rw [h.kind]; rfl)
  change photonCtFactor P.δ₃ (photonMomentum₂ C (fun _ => p'-p) (h.mom p' p ℓ) s)
    (h.L μ u v a s) (h.L μ u v a w) = _
  rcases h.ct_pair t with ⟨hs,hw⟩|⟨hs,hw⟩
  · change s = _ at hs
    change w = _ at hw
    rw [hs,hw,h.at_ct,h.L_eval,h.L_eval]
    rfl
  · change s = _ at hs
    change w = _ at hw
    rw [hs,hw,h.at_ct,h.L_eval,h.L_eval]
    exact (photonCtFactor_neg _ _ _ _).trans (photonCtFactor_comm _ _ _ _)

theorem photon_lines (P : Params) (p' p : Vec) (ℓ : Fin (n+1) → Vec) (μ u v : Index) (a : Assign)
    [Fintype (PhotonLine C)] :
    (∏ g : PhotonLine C, (1/I) * photonPropagator P.mγ P.Λ P.ε (h.mom p' p ℓ (.inr g))
        (h.L μ u v a g.1) (h.L μ u v a g.head)) =
      (1/I)^4 * strand (prop P P.ε (ℓ 0)) u v a := by
  rw [h.prod_g,Fin.prod_univ_four]
  simp [h.src,h.dst,h.mom_g,h.L_eval,start,finish,lor,pG,strand,prop,photonPropagator_neg']
  rw [photonPropagator_comm' _ _ _ _ (a 1).1 (a 0).2,
    photonPropagator_comm' _ _ _ _ (a 2).1 (a 1).2]
  ring
end Valid

end Path

end
end QED.ChainPilot.Spectral
end
