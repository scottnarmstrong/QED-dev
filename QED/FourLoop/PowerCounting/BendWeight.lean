/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendRoute
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominated convergence of a complete spin and Lorentz component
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

theorem piece (hc : External C) (ha : Permitted α β C)
    (ht : Clear P Φ po pi q C θ) {A : Labels (FermionLine C) F}
    (h : paid (massCount α β) A) (c : ℂ) :
    Passage (L:=n C)
      (fun ε x => c * (skeleton {P with ε} Φ D g α β lor (lineMomentum₂ C po pi q x) *
        denoms ε (particle Φ A) (fun f => lineMomentum₂ C po pi q x (.inl f))))
      (fun ε x => c * (reduced P Φ D g α β lor (along po pi q C θ x) ε *
        listed A (kernels Φ ε (fun f => along po pi q C θ x (.inl f))))) := by
  obtain ⟨h₁,h₄⟩ := both hc (adequate P α β ha (paid_map Φ h))
  choose m δ hg hm using ht.allowance
  have hl (i : Line C) (M : ℝ) (hM : M ∈ full P (particle Φ A) i) : (m i)^2 ≤ M^2 :=
    hm i M (allowed P Φ A i M hM)
  have hh := controlled (N:=lifted (C:=C) P Φ D g α β lor) ht.cont hl hg
    (proper P α β ha (paid_map Φ h)) h₁ h₄ (fun i => (extension_spec
      (polynomial P Φ D g α β lor i)).2.1)
    (fun i => (extension_spec (polynomial P Φ D g α β lor i)).2.2) c
  refine hh.congr ?_ ?_
  · intro ε _ x
    rw [pieces, lineG_cv (N:=numerators P Φ D g α β lor C)
      (fun i => lifted_real P Φ D g α β lor i)]
    simp only [momentum_eq]
    rfl
  · intro ε _ x
    rw [reduced_piece]
    rfl

variable [Fintype F]

def complexTerm (w : Line C → CVec) (ε : ℝ) :=
  if Permitted α β C then
    reduced P Φ D g α β lor w ε * pool Φ (massCount (C:=C) α β)
      (kernels Φ ε (fun f => w (.inl f)))
  else 0

theorem index_passage (hc : External C) (hv : PV Φ.mass Φ.coeff)
    (ht : Clear P Φ po pi q C θ) :
    Passage (L:=n C)
      (fun ε x => term {P with ε} Φ D g α β lor (lineMomentum₂ C po pi q x))
      (fun ε x => complexTerm P Φ D g α β lor (along po pi q C θ x) ε) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed Φ hv (massCount (C:=C) α β) (parity α β)
    have hh := Passage.sum (L:=n C) Finset.univ _ _ fun j _ =>
      piece P Φ D g α β lor po pi q hc ha ht (W.pass j) (W.weight j)
    refine hh.congr ?_ ?_
    · intro ε hε x
      rw [term,value_real Φ W hε,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    · intro ε hε x
      rw [complexTerm,ite_eq_left ha,W.value _ (ht.valid x hε),Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · refine Passage.zero.congr ?_ ?_
    · intro ε _ x
      rw [term,skeleton,forbidden {P with ε} Φ D g α β lor ha
        (fun f => lineMomentum₂ C po pi q x (.inl f)),zero_mul,zero_mul]
    · intro ε _ x
      rw [complexTerm,ite_eq_right ha]

end
end QED.PowerCounting
end
