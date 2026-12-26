/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common contour covering all flavors and all pieces of a given graph
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (po pi : Fin nf → Vec) (q : Fin na → Vec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)
variable {θ : Shift (n C)}

def occurs (i : Line C) (M : ℝ) : Prop :=
  Sum.elim (fun _ => ∃ x, Φ.mass x = M) (fun _ => M = P.mγ ∨ M = P.Λ) i

structure Clear (C : Contraction nf na κ) (θ : Shift (n C)) : Prop where
  cont : Continuous θ
  allowance : ∀ i, ∃ m δ, Gap (coefficients C i) (extPart C po pi q i) θ m δ ∧
    ∀ M, occurs P Φ i M → m^2 ≤ M^2

theorem allowed (A : Labels (FermionLine C) F) (i : Line C)
    (M : ℝ) (h : M ∈ full P (particle Φ A) i) : occurs P Φ i M := by
  rcases i with f|u
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact ⟨x,rfl⟩
  · change M ∈ [P.mγ,P.Λ] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h

def along (C : Contraction nf na κ) (θ : Shift (n C)) (x : Loops (n C)) (i : Line C) :=
  lc (coefficients C i) (extPart C po pi q i) (bent θ x)

theorem Clear.valid {P : Params} {Φ : Lepton.Flavors F}
    {po pi : Fin nf → Vec} {q : Fin na → Vec}
    (h : Clear P Φ po pi q C θ) (x : Loops (n C)) {ε : ℝ} (hε : 0 ≤ ε) :
    Resolvent Φ.mass
      (kernels Φ ε (fun f : FermionLine C => along po pi q C θ x (.inl f))) := by
  apply resolvent
  intro f y
  obtain ⟨m,δ,hg,hM⟩ := h.allowance (.inl f)
  exact hg.final_ne (hM _ ⟨y,rfl⟩) hε x

def lifted (i : Line C) := extension (polynomial P Φ D g α β lor i)

theorem lifted_real (i : Line C) (k : Vec) :
    lifted P Φ D g α β lor i (cv k) = numerators P Φ D g α β lor C i k :=
  (extension_spec _).1 _

def reduced (w : Line C → CVec) (ε : ℝ) :=
  (∏ f, lifted P Φ D g α β lor (.inl f : Line C) (w (.inl f))) *
    ∏ u, lifted P Φ D g α β lor (.inr u : Line C) (w (.inr u)) *
      dProdC ε [P.mγ,P.Λ] (w (.inr u))

theorem reduced_piece (w : Line C → CVec) (ε : ℝ) (A : Labels (FermionLine C) F) :
    reduced P Φ D g α β lor w ε *
        listed A (kernels Φ ε (fun f => w (.inl f))) =
    ∏ i, lifted (C:=C) P Φ D g α β lor i (w i) * dProdC ε (full P (particle Φ A) i) (w i) := by
  rw [reduced,listed_complex,Fintype.prod_sum_type]
  simp only [full,Sum.elim_inl,Sum.elim_inr,Finset.prod_mul_distrib]
  ring

end
end QED.PowerCounting
end
