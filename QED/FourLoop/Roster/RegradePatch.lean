/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripApply
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower fermion and photon insertions without dividing by a counterterm
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.ChainProof.Enum
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof.SetCLink
open QED.CyclePilot
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Charge
noncomputable section


open VertexReduction Ledger
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {g : Graded.Grading κ}


open Graded
structure Change where
  fermion : ℕ
  photon : ℕ

/-- The grade determining a copy of a fixed, unmarked contraction. -/
def Change.grade (c : Change) (κ : Fin N → Wick.VertexKind) : Grading κ :=
  fun v => if κ v.1 = .fermionCt then c.fermion else c.photon

/-- The zero-level data of this auxiliary scheme are read only by a previously
identified lower graph. There is no assertion that it solves the on-shell conditions. -/
def Change.patch (c : Change) (e : ℝ) {F : Type} (D : Counterterms F) : Counterterms F where
  d₁ _ _ := 0
  d₂ f _ := e^(2*c.fermion) * D.d₂ f c.fermion
  dm f _ := e^(2*c.fermion) * D.dm f c.fermion
  d₃ _ := e^(2*c.photon) * D.d₃ c.photon

section
variable {F : Type} (c : Change) (P : Params) (Φ : Lepton.Flavors F)
    (D : Counterterms F)

theorem Change.part_eq (φ : Graded.Flavoring F κ)
    (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
    (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (kA : Wick.PhotonSlot κ → Fin 4 → ℝ)
    (t : Fin N) (ht : κ t ≠ .gaugeCt) :
    part P Φ D φ (c.grade κ) α β lor kψ kA t =
      part P Φ (c.patch P.e D) φ 0 α β lor kψ kA t := by
  have h (n : ℕ) (x : ℝ) : P.e ^ (2 * (n+1)) * x =
      P.e ^ 2 * (P.e ^ (2*n) * x) := by rw [show 2*(n+1) = 2+2*n by omega,pow_add,mul_assoc]
  unfold part
  simp only [level,patch,grade,Pi.zero_apply]
  unfold Wick.vertexFactor
  split
  · rfl
  · contradiction
  · rename_i he
    simp [he,h]
  · rename_i he
    simp [he,h]

variable {nf na : ℕ} (K : Contraction nf na κ)
    (pIn : Fin nf → Momentum) (kIn : Fin na → Momentum)
    (k : Line K → Momentum) (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4)

theorem Change.single (h : ∀ t, κ t ≠ .gaugeCt) (φ : Graded.Flavoring F κ) :
    Graded.contractionAmplitude P Φ D K φ (c.grade κ) pIn kIn k αOut βIn μ =
    Graded.contractionAmplitude P Φ (c.patch P.e D) K φ 0 pIn kIn k αOut βIn μ := by
  classical
  unfold Graded.contractionAmplitude
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun q _ => ?_
  congr 3
  exact Finset.prod_congr rfl fun t _ => c.part_eq P Φ D φ a b q
    (psiMomentum₂ K pIn k) (photonMomentum₂ K kIn k) t (h t)

theorem Change.regulated [Fintype F] [DecidableEq F] (h : ∀ t, κ t ≠ .gaugeCt) :
    Graded.regulatedAmplitude P Φ D K (c.grade κ) pIn kIn k αOut βIn μ =
    Graded.regulatedAmplitude P Φ (c.patch P.e D) K 0 pIn kIn k αOut βIn μ := by
  unfold Graded.regulatedAmplitude
  simp only [c.single P Φ D K pIn kIn k αOut βIn μ h]
end

end
end QED.OrderNine.Campaign.Charge
end
