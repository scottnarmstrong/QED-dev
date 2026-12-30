/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.Fast
import Mathlib.Tactic.Ring

/-!
# The sparse column check gives the same Boolean as the original test

The two sums of factors removed from the computation suffice to compare the accumulators. Their
contribution to the difference tested at the end is zero.
-/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsB

open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows
open QED.Quadrature.ComplexPanel (bindN bindZ bindN_eq bindZ_eq)
open QED.Quadrature.Residual (test)

noncomputable section

/-- Delaying the arithmetic leaves the result and the failure on short powers unchanged. -/
theorem evaluate_eq : ∀ (l : List ℤ) (Y : List ℕ) (p n : ℕ) (c : ℤ → Bool),
    evaluate l Y p n c = evK l Y p n c
  | [], _, _, _, _ => (bindZ_eq _ _).symm
  | _ :: _, [], _, _, _ => rfl
  | .ofNat k :: l, y :: Y, p, n, c => by
    change evaluate l Y (p + k * y) n c = bindN (p + k * y) fun p => evK l Y p n c
    rw [bindN_eq, evaluate_eq l]
  | .negSucc k :: l, y :: Y, p, n, c => by
    change evaluate l Y p (n + (k + 1) * y) c =
      bindN (n + (k + 1) * y) fun n => evK l Y p n c
    rw [bindN_eq, evaluate_eq l]

/-- Delayed evaluation gives the same list of values. -/
theorem evaluateAll_eq (r : ℕ) (Y : List ℕ) : ∀ (ls : List (List ℤ)) (c : List ℤ → Bool),
    evaluateAll r Y ls c = evsK Y ls c
  | [], _ => rfl
  | l :: ls, c => by
    change evaluate l Y r r (fun z => tagged r z fun v =>
      evaluateAll r Y ls fun vs => c (v :: vs)) =
      evK l Y 0 0 fun z => evsK Y ls fun zs => c (z :: zs)
    have key (z : ℤ) (f : ℤ → Bool) : tagged r z f = f z := by
      cases z <;> simp only [tagged, bindN_eq, Nat.sub_eq, Nat.add_eq, Nat.add_sub_cancel]
    simp only [evaluate_eq, key, evaluateAll_eq r Y ls]
    simpa using evK_add r l Y 0 0 (fun z => evsK Y ls fun zs => c (z :: zs))

/-- The entries handed to the column test are unchanged. -/
theorem entries_eq (U : ITree Vals) (Y : List ℕ) (d : ℕ) :
    ∀ (es : List (ℕ × List (List ℤ))) (c : Entries → Bool), entries U Y d es c = entK U Y d es c
  | [], _ => rfl
  | e :: es, c => by
    change Fn.rec (motive := fun _ => Bool) (fun _ q _ _ V => and (Nat.ble q d)
      (evaluateAll e.1 (dropL (d - q) Y) e.2
      fun zs => entries U Y d es fun r => c ((V, zs) :: r))) (U.get e.1) = _
    simp only [evaluateAll_eq, entries_eq U Y d es]
    rfl

/-- The second test may include extra products of the common offset with sums a and b. -/
def Equivalent (z : ℕ) (f g : Four) : Prop :=
  ∀ p n s t a b, f p n s t = g (p + z * a) (n + z * b) (s + a) (t + b)

/-- The temporary offset does not change either sum. -/
theorem carry_eq (u p s : ℕ) (f : ℕ → ℕ → Bool) : carry u p s f = f p s := by
  simp only [carry, bindN_eq, Nat.sub_eq, Nat.add_eq, Nat.add_sub_cancel]

/-- A convolution may omit the terms equal to the offset. -/
theorem sparse_eq {z : ℕ} {f g : Four} (h : Equivalent z f g) :
    ∀ (us : List ℕ) (zs : List ℤ), Equivalent z
      (fun p n s t => sparse z us zs p n s t f)
      (fun p n s t => conv us zs p n s t g)
  | [], _ => h
  | _ :: _, [] => h
  | u :: us, .ofNat k :: zs => by
    intro p n s t a b
    change (bif Nat.beq u z then sparse z us zs p n s t f
      else carry u (p + u * k) (s + k) fun x y => sparse z us zs x n y t f) =
        bindN (p + z * a + u * k) fun p => bindN (s + a + k) fun s =>
          conv us zs p (n + z * b) s (t + b) g
    rw [bindN_eq, bindN_eq]
    rw [carry_eq]
    cases hh : Nat.beq u z with
    | false =>
      rw [add_right_comm p, add_right_comm s]
      exact sparse_eq h us zs _ _ _ _ a b
    | true =>
      rw [Nat.eq_of_beq_eq_true hh, add_assoc p, ← mul_add, add_assoc s]
      exact sparse_eq h us zs p n s t (a + k) b
  | u :: us, .negSucc k :: zs => by
    intro p n s t a b
    change (bif Nat.beq u z then sparse z us zs p n s t f
      else carry u (n + u * (k + 1)) (t + (k + 1)) fun x y => sparse z us zs p x s y f) =
        bindN (k + 1) fun k => bindN (n + z * b + u * k) fun n => bindN (t + b + k) fun t =>
          conv us zs (p + z * a) n (s + a) t g
    rw [bindN_eq, bindN_eq, bindN_eq]
    rw [carry_eq]
    cases hh : Nat.beq u z with
    | false =>
      rw [add_right_comm n, add_right_comm t]
      exact sparse_eq h us zs _ _ _ _ a b
    | true =>
      rw [Nat.eq_of_beq_eq_true hh, add_assoc n, ← mul_add, add_assoc t]
      exact sparse_eq h us zs p n s t a (b + (k + 1))

/-- The accumulation over an entire column preserves the relation on the four sums. -/
theorem total_eq {z : ℕ} {f g : Four} (h : Equivalent z f g) (b t : ℕ) :
    ∀ (r : Entries), Equivalent z
      (fun p n s t' => total z b t r p n s t' f)
      (fun p n s t' => sumK b t r p n s t' g)
  | [] => h
  | e :: r => sparse_eq (total_eq h b t r) (dropL b (logOf t e.1).1) e.2

/-- The sparse and full checks of one component have the same result. -/
theorem component_eq (P : Par) (hs gs ls : List ℤ) (V : Logs) (r : Entries)
    (κ e t b : ℕ) : component P hs gs ls V r κ e t b = comp P hs gs ls V r κ e t b := by
  have aux (f : Four) (hf : Equivalent P.low f f) :
      total P.low b t r 0 0 0 0 f = sumK b t r 0 0 0 0 f := by
    simpa using total_eq hf b t r 0 0 0 0 0 0
  unfold component comp
  refine congrArg _ (funext fun p₁ => funext fun n₁ => funext fun s₁ => funext fun t₁ => ?_)
  refine congrArg _ (funext fun p₂ => funext fun n₂ => funext fun s₂ => funext fun t₂ => ?_)
  refine congrArg _ (funext fun p₃ => funext fun n₃ => funext fun s₃ => funext fun t₃ => ?_)
  apply aux
  intro p n s t a d
  simp only [bindN_eq, Nat.add_eq, Nat.mul_eq]
  symm
  refine Eq.trans ?_ (test_add _ _ _ _ _ _ ((P.bp + P.bn) * P.low * (a + d)))
  congr 1 <;> ring

/-- The two tests agree for all the components of one function. -/
theorem components_eq (P : Par) (hs gs : List ℤ) (u : Vals) (r : Entries) :
    components P hs gs u r = comps P hs gs u r := by
  unfold components comps
  simp only [component_eq]

/-- Both versions of the column test give the same result. -/
theorem one_eq (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ)
    (U : ITree Vals) (j : ℕ) (c : Col) :
    one P T D s s' Y U j c = column P T D s s' Y U j c := by
  unfold one column
  simp only [entries_eq, components_eq]

/-- Both tests agree for any list of columns at any starting index. -/
theorem many_eq (P : Par) (T : Kind) (D : ℕ) (s : ℤ) (s' : ℕ) (Y : List ℕ)
    (U : ITree Vals) (S : List Col) : many P T D s s' Y U S = columns P T D s s' Y U S := by
  unfold many columns
  simp only [one_eq]

end

end QED.FourLoop.GroupV.LegsB
