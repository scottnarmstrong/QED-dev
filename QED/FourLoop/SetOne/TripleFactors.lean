/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.TriplePhotons
public import QED.FourLoop.SetOne.TripleFlavors

/-!
# Splitting the internal field products

The factor i for a gauge vertex, 1/i for a propagator, and both indices
of each propagator are retained until after the Wick products split.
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

def Vopen (e : ℝ) (μ u v i j : Index) (y : Four) :=
  I*e*gamma u y.1 j * (I*e*gamma μ y.2.2.1 y.2.1) * (I*e*gamma v i y.2.2.2)

def Vloop (e : ℝ) (a : Pair) (x : Four) :=
  I*e*gamma a.2 x.1 x.2.2.2 * (I*e*gamma a.1 x.2.2.1 x.2.1)

def Fopen (P : Params) (p' p k : Vec) (y : Four) :=
  (1/I)*electronPropagator P.m P.ε (p-k) y.2.1 y.1 *
    ((1/I)*electronPropagator P.m P.ε (p'-k) y.2.2.2 y.2.2.1)

def Floop (P : Params) (k q : Vec) (f : Fin 3) (x : Four) :=
  (1/I)*electronPropagator (P.mass f) P.ε (q+k) x.2.2.2 x.2.2.1 *
    ((1/I)*electronPropagator (P.mass f) P.ε q x.2.1 x.1)

namespace Valid
variable (h : Valid X S)
include h

theorem at_site (P : Params) (α β : Wick.FermionVertex κ → Index)
    (l : Wick.PhotonSlot κ → Index) (kψ : Wick.FermionVertex κ → Vec) (kA : Wick.PhotonSlot κ → Vec)
    (s : Site n) :
    Wick.vertexFactor P.e P.δ₁ P.δ₂ P.δm P.δ₃ P.m α β l kψ kA (X.v s).1 =
    I*P.e*gamma (l (X.a (useSlot S s))) (α (X.v s)) (β (X.v s)) := by
  rw [vertexFactor_eq_of_gauge _ _ _ _ _ _ _ _ _ _ _ (h.gauge s),h.on_gauge]
  rfl

theorem vertex_product (P : Params) (p' p : Vec) (ℓ : Fin (n+1) → Vec)
    (μ u v i j : Index) (a : Assign) (y : Four) (x : Quartet n) :
    (∏ t, Wick.vertexFactor P.e P.δ₁ P.δ₂ P.δm P.δ₃ P.m (h.A i y x) (h.B j y x) (h.L μ u v a)
      (psiMomentum₂ C (fun _ => p) (h.mom p' p ℓ))
      (photonMomentum₂ C (fun _ => p'-p) (h.mom p' p ℓ)) t) =
      Vopen P.e μ u v i j y * (∏ r, Vloop P.e (a (S.bubble r)) (x r)) *
        counter P (a ∘ S.ct) (ℓ 0) := by
  rw [h.splits,Fintype.prod_sum_type,Fintype.prod_prod_type,Fin.prod_univ_three]
  simp only [Fintype.prod_bool,h.ct_rule,h.at_site,h.L_eval,h.A_eval,h.B_eval]
  rfl

theorem electron_product (P : Params) (p' p : Vec) (ℓ : Fin (n+1) → Vec)
    (f : Fin n → Fin 3) (i j : Index) (y : Four) (x : Quartet n) [Fintype (FermionLine C)] :
    (∏ e : FermionLine C, (1/I) * electronPropagator (P.mass ((h.flav f).1 e.1)) P.ε
      (h.mom p' p ℓ (.inl e)) (h.B j y x e.1) (h.A i y x e.tail)) =
      Fopen P p' p (ℓ 0) y * ∏ r, Floop P (ℓ 0) (ℓ r.succ) (f r) (x r) := by
  rw [h.prod_e,Fintype.prod_sum_type,Fintype.prod_prod_type,Fin.prod_univ_two]
  simp only [Fintype.prod_bool,h.head,h.tail,h.flav_at,h.mom_e,h.A_eval,h.B_eval]
  rfl
end Valid

end Path

end
end QED.ChainPilot.Spectral
end
