/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.PortsSpin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The transverse projector in the complex Minkowski metric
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

def eta (a b : Id) := (QED.Minkowski.metric a b : ℂ)
def signAt (a : Id) := eta a a
def cov (k : CVec) (a : Id) := signAt a * k a
def transverse (k : CVec) (a b : Id) := dotC k k * eta a b - cov k a * cov k b

theorem as_eta (a b : Id) : (QED.Minkowski.metric a b : ℂ) = eta a b := rfl

theorem diagonal (a b : Id) : eta a b = if b = a then signAt a else 0 := by
  by_cases h : b = a
  · rw [ite_eq_left h,h,signAt]
  · simp [eta,QED.Minkowski.metric,Ne.symm h,h]

theorem diagonal' (a b : Id) : eta a b = if a = b then signAt b else 0 := by
  by_cases h : a = b
  · rw [ite_eq_left h,h,signAt]
  · simp [eta,QED.Minkowski.metric,h]

theorem sign_sq (a : Id) : signAt a * signAt a = 1 := by
  simp [signAt,eta,QED.Minkowski.metric]
  split <;> simp

theorem dot_sum (k : CVec) : dotC k k = ∑ i, cov k i * k i := by
  unfold dotC
  simp [as_eta,diagonal,cov]

theorem peel (k : CVec) (a b : Id) :
    signAt a * signAt b * Tube.tensor k (a,b) = transverse k a b := by
  have hs : signAt a * signAt b * eta a b = eta a b := by
    rw [diagonal]
    split
    · subst b
      rw [sign_sq,one_mul]
    · rw [mul_zero]
  rw [transverse,← hs,Tube.tensor,cov,cov,eta]
  ring

theorem null (k : CVec) (b : Id) : ∑ i, cov k i * Tube.tensor k (i,b) = 0 := by
  simp only [Tube.tensor,as_eta,mul_sub,Finset.sum_sub_distrib,← mul_assoc,
    ← Finset.sum_mul,← dot_sum]
  simp [diagonal',cov]
  linear_combination k b * dotC k k * sign_sq b

theorem merge (k : CVec) (a b : Id) :
    ∑ i, ∑ j, Tube.tensor k (a,i) * eta i j * Tube.tensor k (j,b) =
      dotC k k * Tube.tensor k (a,b) := by
  have hs (i) : Tube.tensor k (a,i) * signAt i =
      (if i = a then dotC k k else 0) - k a * cov k i := by
    simp only [Tube.tensor,as_eta,diagonal,cov]
    split
    · subst i
      rw [sub_mul,mul_assoc,sign_sq,mul_one]
      ring
    · ring
  simp only [diagonal, mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp only [hs,sub_mul,Finset.sum_sub_distrib,mul_assoc (k a),← Finset.mul_sum,null]
  simp
end
end QED.ChainPilot.Marked.Coil.Panel.Ports
end
