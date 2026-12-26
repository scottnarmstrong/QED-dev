/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factoring off the external spin vertices without dividing by their values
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

section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
def outside (p : A → B) (u : B → ℂ) := ∏ b ∈ (Finset.univ.image p)ᶜ, u b

theorem collect {p : A → B} (hp : Function.Injective p) (u v : B → ℂ)
    (h : ∀ b, (∀ a, p a ≠ b) → u b = v b) :
    ∏ b, u b = outside p v * ∏ a, u (p a) := by
  have hv : outside p v = outside p u := by
    unfold outside
    exact Finset.prod_congr rfl fun b hb => (h b fun a ha =>
      Finset.mem_compl.mp hb (Finset.mem_image.mpr ⟨a,Finset.mem_univ a,ha⟩)).symm
  rw [hv,mul_comm,outside,← Finset.prod_image (f:=u) hp.injOn,Finset.prod_mul_prod_compl]
end

def initial (f : FermionLine C) := f.1

theorem initial_inj : Function.Injective (initial (C:=C)) := fun _ _ h => Subtype.ext h

def spinBoundary (C : Contraction nf na κ) :=
  outside (initial (C:=C))
    (spinAt P Φ D g α β lor pIn 0 (C:=C) 0 (fun _ => Φ.openLine))

theorem external_psi {φ : Flavoring F κ} (hp : Preserves Φ C φ) (t : Wick.FermionVertex κ)
    (ht : ∀ f : FermionLine C, initial f ≠ t) :
    spinAt P Φ D g α β lor pIn kIn k φ t =
      spinAt P Φ D g α β lor pIn 0 (C:=C) 0 (fun _ => Φ.openLine) t := by
  cases he : C.1.1 (.inr t) with
  | inr s => exact absurd rfl (ht ⟨t, by simp [he]⟩)
  | inl i =>
    have h := hp (.inr t)
    rw [he] at h
    change Φ.openLine = φ t at h
    unfold spinAt
    rw [← h,at_vertex_eq,at_vertex_eq (p:=psiMomentum₂ C pIn 0)]
    have e (a : Line C → Vec) : psiMomentum₂ C pIn a t = pIn i := by
      unfold psiMomentum₂
      split
      next j hj => rw [Sum.inl.inj (hj.symm.trans he)]
      next _ hj => simp [he] at hj
    simp only [e]

theorem collect_spin (hs : Shared Φ D g C) {φ : Flavoring F κ} (hp : Preserves Φ C φ) :
    (∏ t, spinAt P Φ D g α β lor pIn kIn k φ t) * (∏ f, electronAt P Φ α β k φ f) =
      spinBoundary P Φ D g α β lor pIn C *
       ((∏ f, spinNum P Φ D g α β lor f (k (.inl f))) *
        ∏ f, massFactor Φ P.ε (massCount α β f) (φ f.1) (k (.inl f))) := by
  rw [collect initial_inj _ _ (external_psi P Φ D g α β lor pIn kIn k hp), mul_assoc,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun f _ => spin_line P Φ D g α β lor pIn kIn k hs hp f)

end
end QED.PowerCounting
end
