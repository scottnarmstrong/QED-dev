/-
Released under Apache 2.0.
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error estimates with exact rational weights

Use a single index for each distinct uncertain input. Occurrences in different
rows are collected algebraically before absolute values are taken.
-/

@[expose] public section
open Finset
namespace QFT

structure Ball where
  mid : ℚ
  rad : ℚ
  deriving Repr, DecidableEq

namespace Ball

def Covers (b : Ball) (x : ℝ) := |x - b.mid| ≤ (b.rad:ℝ)

def ofBounds (l u : ℚ) : Ball := ⟨(l+u)/2,(u-l)/2⟩

theorem covers_iff {b : Ball} {x : ℝ} :
    b.Covers x ↔ ((b.mid-b.rad:ℚ):ℝ) ≤ x ∧ x ≤ ((b.mid+b.rad:ℚ):ℝ) := by
  rw [Covers,abs_le]
  push_cast
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem bounds {l u : ℚ} {x : ℝ} (hl : (l:ℝ) ≤ x) (hu : x ≤ (u:ℝ)) :
    (ofBounds l u).Covers x := by
  rw [covers_iff,ofBounds]
  push_cast
  constructor <;> linarith

theorem nonneg {b : Ball} {x : ℝ} (h : b.Covers x) : 0 ≤ (b.rad:ℝ) :=
  (abs_nonneg _).trans h

def product (a b : Ball) : Ball :=
  ⟨a.mid*b.mid,|a.mid| *b.rad + |b.mid| *a.rad + a.rad*b.rad⟩

theorem product_sound {x y : ℝ} {a b : Ball} (ha : a.Covers x) (hb : b.Covers y) :
    (product a b).Covers (x*y) := by
  rw [Covers,product]
  push_cast
  rw [show x*y-a.mid*b.mid = (a.mid:ℝ)*(y-b.mid) + (b.mid:ℝ)*(x-a.mid) +
    (x-a.mid)*(y-b.mid) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (nonneg ha)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def combine (w : ι → ℚ) (b : ι → Ball) : Ball :=
  ⟨∑ i, w i * (b i).mid, ∑ i, |w i| * (b i).rad⟩

def eval (w : ι → ℚ) (x : ι → ℝ) : ℝ := ∑ i, (w i:ℝ) * x i

theorem combine_sound {b : ι → Ball} {x : ι → ℝ} (w : ι → ℚ) (hb : ∀ i, (b i).Covers (x i)) :
    (combine w b).Covers (eval w x) := by
  rw [combine,eval,Covers]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

def collect (w : κ → ι → ℚ) : ι → ℚ := fun i => ∑ k, w k i

theorem collect_eq (w : κ → ι → ℚ) (x : ι → ℝ) :
    (∑ k, eval (w k) x) = eval (collect w) x := by
  simp only [eval,collect,Rat.cast_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem collect_le (w : κ → ι → ℚ) (b : ι → Ball) (hd : ∀ i, 0 ≤ (b i).rad) :
    (combine (collect w) b).rad ≤ ∑ k, (combine (w k) b).rad := by
  simp only [combine,collect]
  rw [Finset.sum_comm (s := (univ : Finset κ))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hd i)

/-- All comparisons are rational. Including the change of center allows for
outward rounding before an estimate is passed to a subsequent certificate. -/
def accepts (b output : Ball) : Bool :=
  decide (|b.mid-output.mid| + b.rad ≤ output.rad)

theorem sound {b output : Ball} {x : ℝ} (hb : b.Covers x) (h : b.accepts output = true) :
    output.Covers x := by
  have hh := of_decide_eq_true h
  have hl : |(b.mid:ℝ)-output.mid| + b.rad ≤ (output.rad:ℝ) := by exact_mod_cast hh
  rw [Covers,show x-output.mid = (b.mid:ℝ)-output.mid+(x-b.mid) by ring]
  exact (abs_add_le _ _).trans ((add_le_add le_rfl hb).trans hl)

end Ball
end QFT
end
