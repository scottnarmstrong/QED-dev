/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.FunTable
public import QED.FourLoop.LoopB.NumberFrame

/-!
# Tables of labels with their bounds and their decay at `d = 4`

An entry `(κ, (B, pw), (p, q))` says that the value of the label `κ` at `d = 4` is at most
`B x ^ (-pw)` for `x ≥ 1`, and at most `C x ^ (-(p / q))` with some constant `C`. In contrast to
`Funs`, the entries are statements about the values at `d = 4` only, so that labels with two
numerators are possible.

* `LabFuns`: all entries of a table are proved; `Funs.labFuns` gives it from a table of convergent
  labels;
* `labFun_of_le`: an entry from one bound with a fractional power;
* `entry`, `LabFuns.entry`: the entry of a label in a table.
-/

@[expose] public section

noncomputable section

open QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumberB

variable {T T' : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)} {κ : ℕ}

/-- All bounds and exponents of a table are proved, for the values at `d = 4`. -/
def LabFuns (T : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)) : Prop :=
  ∀ u ∈ T, LabBound u.1 (u.2.1.1 : ℝ) u.2.1.2 ∧ LabDecays u.1 (u.2.2.1 / u.2.2.2)

/-- The values at `d = 4` of convergent labels satisfy the bounds of the table. -/
theorem Funs.labFuns (h : Funs T) (hc : ∀ u ∈ T, Conv u.1) : LabFuns T := fun u hu =>
  ⟨⟨(h u hu).1.nonneg, fun _ hx => le_of_tendsto
    (tendsto_labVal (hc u hu) (one_pos.trans_le hx)).abs ((h u hu).1.le hx)⟩,
    (h u hu).2.labVal (hc u hu)⟩

theorem LabFuns.nil : LabFuns [] := fun _ h => absurd h List.not_mem_nil

theorem LabFuns.cons {B pw p q : ℕ} (h : LabBound κ (B : ℝ) pw ∧ LabDecays κ ((p : ℝ) / q))
    (hT : LabFuns T) : LabFuns ((κ, (B, pw), (p, q)) :: T) := List.forall_mem_cons.2 ⟨h, hT⟩

theorem LabFuns.append (h : LabFuns T) (h' : LabFuns T') : LabFuns (T ++ T') :=
  List.forall_mem_append.2 ⟨h, h'⟩

/-- **An entry of a table** from one bound with the power `p / q`, which is at least `pw`. -/
theorem labFun_of_le {B pw p q : ℕ} (hq : 0 < q) (hp : pw * q ≤ p)
    (h : ∀ x : ℝ, 1 ≤ x → |labVal x κ| ≤ B * x ^ (-((p : ℝ) / q))) :
    LabBound κ (B : ℝ) pw ∧ LabDecays κ ((p : ℝ) / q) := by
  refine ⟨⟨Nat.cast_nonneg _, fun x hx => (h x hx).trans ?_⟩, .of_le h le_rfl⟩
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← Real.rpow_intCast]
  refine Real.rpow_le_rpow_of_exponent_le hx ?_
  push_cast
  rw [neg_le_neg_iff, le_div_iff₀ (by exact_mod_cast hq)]
  exact_mod_cast hp

/-- The bound and the exponent of a label in a table. -/
def entry (κ : ℕ) : List (ℕ × (ℕ × ℕ) × ℕ × ℕ) → (ℕ × ℕ) × ℕ × ℕ
  | [] => ((0, 0), (0, 1))
  | u :: T => bif Nat.beq u.1 κ then u.2 else entry κ T

/-- The table has an entry for the label. -/
def hasEntry (κ : ℕ) (T : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)) : Bool := T.any fun u => Nat.beq u.1 κ

theorem entry_mem : ∀ {T : List (ℕ × (ℕ × ℕ) × ℕ × ℕ)}, hasEntry κ T = true → (κ, entry κ T) ∈ T
  | [], h => by simp [hasEntry] at h
  | u :: T, h => by
    rw [entry]
    by_cases h1 : u.1 = κ
    · subst h1
      simp
    · have h2 : Nat.beq u.1 κ = false := Bool.eq_false_iff.2 fun h3 => h1 (Nat.eq_of_beq_eq_true h3)
      rw [h2, Bool.cond_false]
      rw [hasEntry, List.any_cons, h2, Bool.false_or] at h
      exact List.mem_cons_of_mem _ (entry_mem h)

/-- **The bound and the decay of a label** that has an entry in the table. -/
theorem LabFuns.entry (h : LabFuns T) (hκ : hasEntry κ T = true) :
    LabBound κ ((entry κ T).1.1 : ℝ) (entry κ T).1.2 ∧
      LabDecays κ ((entry κ T).2.1 / (entry κ T).2.2) :=
  h _ (entry_mem hκ)

/-- The decay of a function that is one label. -/
theorem LabDecays.side {pq : ℕ × ℕ} (h : LabDecays κ (pq.1 / pq.2 : ℝ)) :
    SideDecays (one κ) pq := by
  refine .of_labels (θ := fun _ => (pq.1 / pq.2 : ℝ)) (fun u hu => ?_) fun u hu t ht _ => ?_
  · rw [List.mem_singleton.1 hu]
    exact h
  · rw [List.mem_singleton.1 hu] at ht
    rw [List.mem_singleton.1 ht]
    simp

end QED.FourLoop.LoopB.NumberB

end

end
