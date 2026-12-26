/-
Adapted from QED-dev by Scott Armstrong.
Copyright (c) 2026 Scott Armstrong.
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.StripGraph
public import QED.FourLoop.OpenLine.OpenCodes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact grade loss and new counterterm levels
-/

@[expose] public section

open Complex Filter Topology QED.WickModel QED.Graded
open QED.ChainProof.SetCPauli QED.TwoLoop.Relabel
namespace QED.OrderNine.VertexReduction
noncomputable section

variable {nf na N : ℕ} {κ : Fin N → Wick.VertexKind}
variable {F : Type} {C : Contraction nf na κ} {g : Grading κ}


def level (g : Grading κ) (i : Fin N) := if h : κ i = .gauge then 0 else g ⟨i,h⟩

def original (t : CtVertex (gKinds κ)) : CtVertex κ :=
  ⟨t.1, fun h => t.2 (by rw [gKinds,h]; rfl)⟩

def erase (g : Grading κ) : Grading (gKinds κ) := g ∘ original

def steps (g : Grading κ) (t : Fin N) : ℕ :=
  if κ t = .gaugeCt then level g t + 1 else 0

def lost (g : Grading κ) := ∑ t, steps g t

theorem plain (κ : Fin N → Wick.VertexKind) (t : Fin N) : gKinds κ t ≠ .gaugeCt := by
  rw [gKinds]
  cases κ t <;> decide

theorem levels (g : Grading κ) {i : Fin N} (h : κ i ≠ .gaugeCt) :
    level (erase g) i = level g i := by
  have hx : gKinds κ i = κ i := by
    rw [gKinds]
    cases he : κ i <;> first | rfl | contradiction
  unfold level
  split <;> split <;> first | rfl | grind

theorem cost (g : Grading κ) (i : Fin N) :
    OpenCatalogue.cost (erase g) i + 2 * steps g i = OpenCatalogue.cost g i := by
  have he {a : Fin N → Wick.VertexKind} (x : Grading a) :
      OpenCatalogue.cost x i = (a i).order + 2 * level x i := by
    by_cases h : a i = .gauge <;> simp [level,OpenCatalogue.cost,h]
  rw [he,he,steps]
  by_cases h : κ i = .gaugeCt
  · have hx : gKinds κ i = .gauge := by rw [gKinds,h];rfl
    rw [ite_eq_left h,h,hx,show level (erase g) i = 0 from dite_eq_left hx]
    change 1 + 2*0 + 2 * _ = 3 + 2 * _
    omega
  · rw [ite_eq_right h,levels _ h,gKinds,mul_zero,add_zero]
    cases hi : κ i <;> first | rfl | contradiction

theorem degree (g : Grading κ) :
    gradedOrder (gKinds κ) (erase g) + 2 * lost g = gradedOrder κ g := by
  rw [← OpenCatalogue.sum_cost,← OpenCatalogue.sum_cost,lost,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => cost g i

theorem lower_iff (g : Grading κ) :
    0 < lost g ↔ ∃ t, κ t = .gaugeCt := by
  constructor
  · contrapose!
    intro h
    simp [lost,steps,h]
  · rintro ⟨i,hi⟩
    exact lt_of_lt_of_le (by simp [steps, hi])
      (Finset.single_le_sum (f:=steps g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem third {i : Fin N} (hg : gradedOrder κ g ≤ 9) (h : κ i = .gaugeCt)
    (hi : 3 ≤ level g i) : N = 1 ∧ level g i = 3 := by
  have hc : N ≤ gradedOrder (gKinds κ) (erase g) := by
    rw [← OpenCatalogue.sum_cost]
    simpa using Finset.sum_le_sum (s:=Finset.univ)
      (fun t _ => (show 1 ≤ OpenCatalogue.cost (erase g) t from OpenCatalogue.positive _ _))
  have ht := Finset.single_le_sum (f:=steps g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [steps,ite_eq_left h] at ht
  have hd := degree g
  have hn := i.isLt
  unfold lost at hd
  omega

end
end QED.OrderNine.VertexReduction
end
