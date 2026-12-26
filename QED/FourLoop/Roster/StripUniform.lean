/-
Adapted from QED-dev by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripValue
public import QED.FourLoop.Statement.LevelDomain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The physical regulator hypotheses force uniform charge multipliers
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
namespace QED.OrderNine.VertexReduction
noncomputable section

variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} {C : Contraction nf na κ} {g : Grading κ}


open Numerical.Level
variable {P : Params} {D : Ct}

def Common (D : Ct) (k : ℕ) :=
  ∀ f j, j < k → D.d₁ f j = D.d₁ electron j

theorem common {k : ℕ}
    (hd : IsRenormalizedThrough P (OrderNine.flavors P) D leptonRep k) : Common D k := by
  intro f j hj
  rw [(hd.1 f j hj).1,rep_eq]

theorem zeroed (hd : lower P D) : Common (cleared D 2) 3 := by
  intro f j hj
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
  · subst j
    simp [cleared,replaceAt,Counterterms.withLevel]
  · exact ((below D 2 0).1 f j h).1.trans
      ((common hd f j h).trans ((below D 2 0).1 electron j h).1.symm)

theorem space (g : Grading κ) {i : Fin N} (h : κ i = .gaugeCt) :
    N + 2 * (level g i + 1) ≤ gradedOrder κ g := by
  have hc : N ≤ gradedOrder (gKinds κ) (erase g) := by
    rw [← OpenCatalogue.sum_cost]
    simpa using Finset.sum_le_sum (s:=Finset.univ)
      (fun t _ => (show 1 ≤ OpenCatalogue.cost (erase g) t from OpenCatalogue.positive _ _))
  have ht := Finset.single_le_sum (f:=steps g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [steps,ite_eq_left h] at ht
  have hd := degree g
  unfold lost at hd
  omega

theorem uniform {k : ℕ} (hd : Common D k)
    (hg : gradedOrder κ g < N + 2*(k+1)) (Φ : Lepton.Flavors Fields) :
    Constant Φ D C g := by
  intro φ _ t ht
  have h := space g ht
  have h' : level g t < k := by omega
  rw [hd _ _ h',hd Φ.openLine _ h']

theorem single {C : Contraction 1 na κ} (Φ : Lepton.Flavors F) (E : Counterterms F) (hn : N = 1)
    (hc : ExternalsAttached C) : Constant Φ E C g := by
  subst N
  intro φ hφ i hi
  have he := hφ (.inl 0)
  cases h : C.1.1 (.inl 0) with
  | inl j => exact absurd h (hc.1 _ _)
  | inr j =>
    rw [h] at he
    have hh : κ i ≠ .photonCt := by rw [hi]; decide
    have hj : j = ⟨i,hh⟩ := Subtype.ext (Subsingleton.elim _ _)
    rw [hj] at he
    rw [source,dite_eq_right hh,show φ ⟨i,hh⟩ = Φ.openLine from he]

theorem ninth {C : Contraction 1 na κ} (hd : through P D) (hc : IsOnePI C)
    (hg : gradedOrder κ g ≤ 9) (Φ : Lepton.Flavors Fields) :
    Constant Φ D C g := by
  intro φ hp t ht
  by_cases h : level g t < 3
  · rw [common hd _ _ h,common hd Φ.openLine _ h]
  · exact single Φ D (third hg ht (not_lt.mp h)).1 hc.1 φ hp t ht

theorem sources (hd : lower P D) (hg : gradedOrder κ g ≤ 7)
    (Φ : Lepton.Flavors Fields) : Constant Φ (cleared D 2) C g :=
  uniform (zeroed hd) (by omega) Φ

end
end QED.OrderNine.VertexReduction
end
