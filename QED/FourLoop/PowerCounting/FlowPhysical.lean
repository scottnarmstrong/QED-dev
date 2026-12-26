/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowOrder
public import QED.FourLoop.Roster.StripUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applying the regulator identities of the one-lepton model
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.Numerical.Level QED.OrderNine QED.ChainPilot QED.TwoLoop
open QED.TwoLoop.Relabel
open scoped Classical
variable {P X : Params} {D : Ct} {g : Grading κ}

open QED.ThreeLoop QED.GradedProof.RPi4

theorem moments (hz : 1 + P.c₁ + P.c₂ = 0)
    (hm : P.m ^ 2 + P.c₁ * P.M₁ ^ 2 + P.c₂ * P.M₂ ^ 2 = 0) :
    PV (OrderNine.flavors P).mass (OrderNine.flavors P).coeff := by
  have he : (Finset.univ : Finset Fields).filter (fun x => leptonRep x = electron) =
      Finset.univ := Finset.filter_true_of_mem fun x _ => rep_eq x
  constructor
  · have h := leptonFlavors_blockPV₁ P noHeavy hz (fun j => j.elim0) electron (rep_eq _)
    rw [he] at h
    exact h
  · have h := leptonFlavors_blockPV₂ P noHeavy hm (fun j => j.elim0) electron (rep_eq _)
    rw [he] at h
    exact h

theorem uniform {b : ℕ} (hd : IsRenormalizedThrough X (OrderNine.flavors X) D leptonRep b)
    (Φ : Lepton.Flavors Fields) : Uniform Φ D b := by
  intro x j hj
  have hx := hd.1 x j hj
  have hy := hd.1 Φ.openLine j hj
  rw [rep_eq] at hx hy
  exact ⟨hx.1.trans hy.1.symm,hx.2.1.trans hy.2.1.symm,hx.2.2.trans hy.2.2.symm⟩

theorem cleared_uniform (hd : OrderNine.lower X D) (Φ : Lepton.Flavors Fields) :
    Uniform Φ (cleared D 2) 3 := by
  intro x j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
  · subst j
    simp [cleared,replaceAt,Counterterms.withLevel]
  · have hx := uniform hd Φ x j h
    simpa [cleared,replaceAt,Counterterms.withLevel,h.ne] using hx

theorem ninth (hd : OrderNine.lower X D) (hc : IsOnePI C) (hn : 0 < nf)
    (hg : gradedOrder κ g ≤ 9) (Φ : Lepton.Flavors Fields) : Shared Φ D g C :=
  sufficient Φ D (uniform hd Φ) hc (.inl ⟨hn,by omega⟩)

theorem lower_sources (hd : OrderNine.lower X D) (hc : IsOnePI C)
    (hg : gradedOrder κ g ≤ 7) (Φ : Lepton.Flavors Fields) : Shared Φ (cleared D 2) g C :=
  sufficient Φ _ (cleared_uniform hd Φ) hc (.inr (by omega))

def safe (P : Params) (C : Contraction nf na κ) (pOut pIn : Fin nf → Vec)
    (kIn : Fin na → Vec) := width P.ε (extPart C pOut pIn kIn) / 2

theorem normalized {F : Type} [Fintype F] [DecidableEq F]
    (Φ : Lepton.Flavors F) (E : Counterterms F)
    (hp : 0 < P.ε) (hv : PV Φ.mass Φ.coeff) (hc : IsOnePI C) (hn : 0 < nf+na)
    (hs : Shared Φ E g C)
    (po pi : Fin nf → Vec) (q : Fin na → Vec) (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) :
    Rotates (L:=n C) (safe P C po pi q)
      (VertexReduction.density P Φ E C g po pi q a b μ) := by
  have hh := width_pos hp (extPart C po pi q)
  exact (rotation P Φ E g pi q a b μ po (.of_one hc hn) hs hv hp (half_pos hh)
    (half_lt_self hh)).scale _

end
end QED.PowerCounting
end
