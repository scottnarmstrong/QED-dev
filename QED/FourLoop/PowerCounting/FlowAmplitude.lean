/-
Released under Apache 2.0.
Portions adapted from QED/Frozen/Graded/ContractionAmplitude.lean
by Scott Armstrong (2026, Apache 2.0).
-/
module

public import QED.FourLoop.PowerCounting.FlowLight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rewriting the frozen regulated amplitude with its full internal flavor sum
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
variable (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4)

def matchLegs (C : Contraction nf na κ) : ℂ :=
  if (∀ i t, C.1.1 (.inl i) = .inr t → α t = αOut i) ∧
     (∀ t i, C.1.1 (.inr t) = .inl i → β t = βIn i) ∧
     (∀ j a, C.1.2 (.inl j) = .inr a → lor a = μ j) then 1 else 0

def raw (φ : Flavoring F κ) :=
  matchLegs α β lor αOut βIn μ C *
    ((∏ t, allAt P Φ D g α β lor pIn kIn k φ t) *
     (∏ f, electronAt P Φ α β k φ f) * ∏ u, photonAt P lor k u)

theorem raw_eq (φ : Flavoring F κ) :
    Graded.contractionAmplitude P Φ D C φ g pIn kIn k αOut βIn μ =
      ∑ a, ∑ b, ∑ l, raw P Φ D g a b l pIn kIn k αOut βIn μ φ := rfl

def boundary (C : Contraction nf na κ) :=
  matchLegs α β lor αOut βIn μ C * (spinBoundary P Φ D g α β lor pIn C *
    lightBoundary P Φ D g α β lor kIn C)

def skeleton :=
  (∏ f, spinNum P Φ D g α β lor f (k (.inl f))) *
  ∏ u, lightNum P Φ D g α β lor u (k (.inr u)) * dProd P.ε [P.mγ,P.Λ] (k (.inr u))

theorem unweighted (hs : Shared Φ D g C) (hε : P.ε ≠ 0) {φ : Flavoring F κ}
    (hp : Preserves Φ C φ) :
    raw P Φ D g α β lor pIn kIn k αOut βIn μ φ =
      boundary P Φ D g α β lor pIn kIn αOut βIn μ C *
        (skeleton P Φ D g α β lor k *
          ∏ f, massFactor Φ P.ε (massCount α β f) (φ f.1) (k (.inl f))) := by
  have regroup (a b c d : ℂ) : a * b * c * d = (a*c)*(b*d) := by ring
  rw [raw, split_vertices, regroup,collect_spin P Φ D g α β lor pIn kIn k hs hp,
    collect_light P Φ D g α β lor kIn k hε,boundary,skeleton]
  ring

theorem sum_inside {A B L X : Type} [Fintype A] [Fintype B] [Fintype L]
    (S : Finset X) (w : X → ℂ) (G : A → B → L → X → ℂ) :
    ∑ x ∈ S, w x * ∑ a, ∑ b, ∑ l, G a b l x =
      ∑ a, ∑ b, ∑ l, ∑ x ∈ S, w x * G a b l x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

variable [Fintype F] [DecidableEq F]

def term := skeleton P Φ D g α β lor k *
  weighted Φ P.ε (massCount (C:=C) α β) (fun f => k (.inl f))

theorem combine (hs : Shared Φ D g C) (hε : P.ε ≠ 0) :
    Graded.regulatedAmplitude P Φ D C g pIn kIn k αOut βIn μ =
      ∑ a, ∑ b, ∑ l, boundary P Φ D g a b l pIn kIn αOut βIn μ C *
        term P Φ D g a b l k := by
  unfold Graded.regulatedAmplitude
  simp only [raw_eq]
  rw [sum_inside _ _ (fun a b l => raw P Φ D g a b l pIn kIn k αOut βIn μ)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [term,weighted,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ hφ => ?_
  rw [unweighted P Φ D g a b l pIn kIn k αOut βIn μ hs hε (Finset.mem_filter.mp hφ).2]
  ring

end
end QED.PowerCounting
end
