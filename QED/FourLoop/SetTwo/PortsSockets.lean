/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsMetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Contraction inside a marked photon line at both insertion ports
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}

open Photon (plain)

def diff (P : Params) (ε : ℝ) (k : CVec) :=
  (denC P.mγ ε k)⁻¹ - (denC P.Λ ε k)⁻¹

def light (P : Params) (ε : ℝ) (k : CVec) (a b : Id) :=
  1/I * diff P ε k * eta a b

theorem connect (P : Params) (k : CVec) (a b : Id) :
    wire P (-k) a b = light P 0 k a b := by
  simp only [wire,phC,denC,Photon.dot_neg,light,diff,eta]
  ring

def twice (X : Id → Id → ℂ) (Y : Duo → ℂ) (a b : Id) :=
  ∑ d : Fin 2 → Duo, (X a (d 0).1 * X (d 0).2 (d 1).1 * X (d 1).2 b) * (Y (d 0) * Y (d 1))

def once (X : Id → Id → ℂ) (Y : Duo → ℂ) (a b : Id) :=
  ∑ d : Duo, X a d.1 * X d.2 b * Y d

def pair : Duo × Duo ≃ (Fin 2 → Duo) where
  toFun x := ![x.1,x.2]
  invFun x := (x 0,x 1)
  left_inv _ := rfl
  right_inv x := by funext i;fin_cases i <;> rfl

theorem two_port (k : CVec) (a b : Id) :
    twice eta (Tube.tensor k) a b = dotC k k * transverse k a b := by
  have he (i j l v : Id) :
      eta a i * eta j l * eta v b * (Tube.tensor k (i,j) * Tube.tensor k (l,v)) =
        if i = a then if v = b then
          signAt a * signAt b * (Tube.tensor k (a,j) * eta j l * Tube.tensor k (l,b))
        else 0 else 0 := by
    rw [diagonal a i,diagonal' v b]
    split_ifs with h g
    · rw [h,g]
      ring
    all_goals ring
  rw [twice,← pair.sum_comp]
  have p₀ (d) : pair d 0 = d.1 := rfl
  have p₁ (d) : pair d 1 = d.2 := rfl
  simp only [p₀,p₁,Fintype.sum_prod_type,he]
  simp only [← Finset.ite_sum_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.mul_sum,merge,← peel]
  ring

theorem one_port (k : CVec) (a b : Id) :
    once eta (Tube.tensor k) a b = transverse k a b := by
  rw [once,Fintype.sum_prod_type]
  simp [diagonal' _ b,diagonal a,← peel]
def singly (P : Params) (ε : ℝ) (k : CVec) (a b : Id) :=
  (1/I) * Photon.alpha P * diff P ε k ^ 2 * transverse k a b

def doubly (P : Params) (k : CVec) (a b : Id) :=
  singly P 0 k a b * (Photon.alpha P * dotC k k * diff P 0 k)

theorem once_eq (P : Params) (k : CVec) (a b : Id) :
    once (light P 0 k) (plain P k) a b = singly P 0 k a b := by
  rw [singly,← one_port,once,once,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold light plain
  field_simp

theorem twice_eq (P : Params) (k : CVec) (a b : Id) :
    twice (light P 0 k) (plain P k) a b = doubly P k a b := by
  have h : doubly P k a b = (1/I) * Photon.alpha P ^ 2 * diff P 0 k ^ 3 *
      twice eta (Tube.tensor k) a b := by
    rw [two_port,doubly,singly]
    ring
  rw [h,twice,twice,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold light plain
  field_simp

end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
