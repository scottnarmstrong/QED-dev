/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowSlot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product reindexing and denominator bounds for internal photon lines
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Bridge
open Complex (I)
open scoped Classical
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (pIn : Fin nf → Vec) (kIn : Fin na → Vec) (k : Line C → Vec)

def lightBoundary (C : Contraction nf na κ) :=
  outside (side (C:=C)) (lightAt (C:=C) P Φ D g α β lor kIn 0)

theorem external_light (a : Wick.PhotonSlot κ)
    (ha : ∀ b : PhotonLine C ⊕ PhotonLine C, side b ≠ a) :
    lightAt P Φ D g α β lor kIn k a = lightAt (C:=C) P Φ D g α β lor kIn 0 a := by
  unfold lightAt photonMomentum₂
  simp only [← current_formula,current,absent ha]

theorem internal_light (a b : Wick.PhotonSlot κ) (he : C.1.2 (.inr b) = .inr a) :
    photonMomentum₂ C kIn k a = current k a := by
  have hx (j : Fin na) : C.1.2 (.inl j) ≠ .inr a := by
    intro h
    have := C.1.2.injective (h.trans he.symm)
    contradiction
  simp [photonMomentum₂,hx,current_formula]

def lightNum (u : PhotonLine C) (x : Vec) :=
  lightVertex P Φ D g α β lor u.head x * lightVertex P Φ D g α β lor u.1 (-x) *
    ((1 / I) * ((Minkowski.metric (lor u.1) (lor u.head) * (P.Λ ^ 2 - P.mγ ^ 2) : ℝ) : ℂ))

def lightOrder (u : PhotonLine C) := lightDegree u.head + lightDegree u.1

theorem light_exact (u : PhotonLine C) : lightOrder u + atLight u = 4 := by
  unfold lightOrder lightDegree atLight atSlot
  split_ifs <;> decide

theorem lightNum_poly (u : PhotonLine C) :
    AffPoly (lightOrder u) (lightNum P Φ D g α β lor u) := by
  have h := (slot_poly P Φ D g α β lor u.head 1).mul (slot_poly P Φ D g α β lor u.1 (-1))
  simp only [one_smul,neg_one_smul] at h
  exact h.mul (AffPoly.const _)

def photonAt (u : PhotonLine C) :=
  (1 / I) * QED.OneLoop.photonPropagator P.mγ P.Λ P.ε (k (.inr u)) (lor u.1) (lor u.head)

theorem photon_line (hε : P.ε ≠ 0) (u : PhotonLine C) :
    lightAt P Φ D g α β lor kIn k u.head * lightAt P Φ D g α β lor kIn k u.1 *
      photonAt P lor k u =
    lightNum P Φ D g α β lor u (k (.inr u)) * dProd P.ε [P.mγ,P.Λ] (k (.inr u)) := by
  unfold lightAt photonAt lightNum
  rw [internal_light kIn k _ _ (photon u),internal_light kIn k _ _ (back u),head,foot,
      photonPropagator_eq_mul _ _ hε]
  simp only [dProd,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
  ring

theorem collect_light (hε : P.ε ≠ 0) :
    (∏ a, lightAt P Φ D g α β lor kIn k a) * (∏ u, photonAt P lor k u) =
      lightBoundary P Φ D g α β lor kIn C *
       (∏ u : PhotonLine C, lightNum P Φ D g α β lor u (k (.inr u)) *
         dProd P.ε [P.mγ,P.Λ] (k (.inr u))) := by
  rw [collect side_inj _ _ (external_light P Φ D g α β lor kIn k), Fintype.prod_sum_type,
    mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun u _ => photon_line P Φ D g α β lor kIn k hε u)

end
end QED.PowerCounting
end
