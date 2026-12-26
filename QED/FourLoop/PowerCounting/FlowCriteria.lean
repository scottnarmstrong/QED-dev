/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowAmplitude
public import QED.FourLoop.PowerCounting.FlowEnough
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verifying the graph decay inequalities for every summand of the expansion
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

def degrees (C : Contraction nf na κ) : Line C → ℕ :=
  Sum.elim (spinOrder α β) lightOrder

def numerators (C : Contraction nf na κ) : Line C → Vec → ℂ :=
  Sum.elim (spinNum P Φ D g α β lor) (lightNum P Φ D g α β lor)

theorem polynomial (i : Line C) :
    AffPoly (degrees α β C i) (numerators P Φ D g α β lor C i) := by
  rcases i with f|u
  · exact spinNum_poly P Φ D g α β lor f
  · exact lightNum_poly P Φ D g α β lor u

def full (a : Masses (FermionLine C)) : Masses (Line C) :=
  Sum.elim a (fun _ => [P.mγ,P.Λ])

def decay (a : Masses (FermionLine C)) (i : Line C) :=
  2 * (full P a i).length - degrees α β C i

variable {a : Masses (FermionLine C)}

theorem proper (ha : Permitted α β C) (h : paid (massCount α β) a) (i : Line C) :
    degrees α β C i ≤ 2 * (full P a i).length := by
  rcases i with f|u
  · change spinOrder α β f ≤ 2 * (a f).length
    have := spin_exact α β ha f
    have := h.1 f
    omega
  · change lightOrder u ≤ 2 * 2
    have := light_exact u
    omega

theorem fermion_decay (ha : Permitted α β C) (h : paid (massCount α β) a)
    (f : FermionLine C) :
    decay P α β a (.inl f) = atSpin f + (massCount α β f + 2 * ((a f).length - 1)) := by
  change 2 * (a f).length - spinOrder α β f = _
  have := spin_exact α β ha f
  have := h.1 f
  omega

theorem adequate (ha : Permitted α β C) (h : paid (massCount α β) a) :
    Enough (decay P α β a) := by
  constructor
  · intro u
    change atLight u ≤ 2 * 2 - lightOrder u
    have := light_exact u
    omega
  · intro f
    rw [fermion_decay P α β ha h f]
    exact Nat.le_add_right _ _
  · intro z
    simp only [fermion_decay P α β ha h,Nat.add_sub_cancel_left,Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact (h.2 z).2

theorem pieces (a : Masses (FermionLine C)) :
    skeleton P Φ D g α β lor k * denoms P.ε a (fun f => k (.inl f)) =
      ∏ i, numerators P Φ D g α β lor C i (k i) * dProd P.ε (full P a i) (k i) := by
  unfold skeleton denoms
  rw [Fintype.prod_sum_type]
  simp only [full,numerators,Sum.elim_inl,Sum.elim_inr,Finset.prod_mul_distrib]
  ring

end
end QED.PowerCounting
end
