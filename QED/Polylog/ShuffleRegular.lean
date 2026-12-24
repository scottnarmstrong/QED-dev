/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLBasic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Shuffle regularization over any alphabet

Let `φ` be a real function of words that is multiplicative for the shuffle product and vanishes on
the one-letter word `s`. Then `φ (sᵏ · c · v) = (-1)ᵏ ∑ φ (c · x)` over the shuffles `x` of `sᵏ` and
`v`, and `φ (sᵏ) = 0` for `k > 0`. For `c ≠ s` no word on the right starts with `s`. The mirror
image removes the letters at the end of a word.

## Main definitions

* `QED.Polylog.regLead`, `QED.Polylog.regTrail`: the combinations without leading, respectively
  trailing, letters `s`.

## Main results

* `QED.Polylog.sum_regLead`, `QED.Polylog.sum_regTrail`: `φ` has the same value on them.
-/

@[expose] public section

open QED.Polylog.HPL

namespace QED.Polylog

variable {α : Type*}

/-- The sum of `f` over the shuffles of two words. -/
noncomputable def shSum (u v : List α) (f : List α → ℝ) : ℝ := ((shuffle u v).map f).sum

@[simp] theorem shSum_nil_left (v : List α) (f : List α → ℝ) : shSum [] v f = f v := by
  simp [shSum]

@[simp] theorem shSum_nil_right (u : List α) (f : List α → ℝ) : shSum u [] f = f u := by
  simp [shSum]

theorem shSum_cons_cons (a b : α) (u v : List α) (f : List α → ℝ) :
    shSum (a :: u) (b :: v) f =
      shSum u (b :: v) (fun x => f (a :: x)) + shSum (a :: u) v fun x => f (b :: x) := by
  simp [shSum, shuffle_cons_cons, Function.comp_def]

theorem shSum_add (u v : List α) (f g : List α → ℝ) :
    shSum u v (fun x => f x + g x) = shSum u v f + shSum u v g := by
  simp [shSum, List.sum_map_add]

theorem shSum_mul (u v : List α) (c : ℝ) (f : List α → ℝ) :
    shSum u v (fun x => c * f x) = c * shSum u v f := by
  simp [shSum, List.sum_map_mul_left]

/-! ### Leading letters -/

/-- Inserting one more letter `s` into the shuffles of `sᵏ` with `v`. -/
theorem shSum_single_replicate (s : α) : ∀ (k : ℕ) (v : List α) (f : List α → ℝ),
    shSum [s] v (fun u => shSum (List.replicate k s) u f) =
      (k + 1) * shSum (List.replicate (k + 1) s) v f
  | 0, v, f => by simp
  | k + 1, [], f => by
    have h := shSum_single_replicate s k [] fun x => f (s :: x)
    simp only [shSum_nil_right] at h ⊢
    rw [List.replicate_succ, shSum_cons_cons, h, shSum_nil_right]
    simp only [List.replicate_succ]
    push_cast
    ring
  | k + 1, c :: v, f => by
    have h1 := shSum_single_replicate s k (c :: v) fun x => f (s :: x)
    have h2 := shSum_single_replicate s (k + 1) v fun x => f (c :: x)
    rw [shSum_cons_cons, shSum_nil_left] at h1 ⊢
    simp only [List.replicate_succ, shSum_cons_cons, shSum_add] at h1 h2 ⊢
    push_cast at h2 ⊢
    linear_combination h1 + h2

/-- The shuffle of `s` with `sᵏ · v`. -/
theorem shSum_single_append (s : α) (v : List α) : ∀ (k : ℕ) (f : List α → ℝ) (c : α),
    shSum [s] (List.replicate k s ++ c :: v) f =
      (k + 1) * f (List.replicate (k + 1) s ++ c :: v) +
        shSum [s] v fun u => f (List.replicate k s ++ c :: u)
  | 0, f, c => by simp [shSum_cons_cons]
  | k + 1, f, c => by
    have h := shSum_single_append s v k (fun x => f (s :: x)) c
    rw [List.replicate_succ, List.cons_append, shSum_cons_cons, shSum_nil_left, h]
    simp only [List.replicate_succ, List.cons_append]
    push_cast
    ring

theorem shSum_single_self (s : α) : ∀ (k : ℕ) (f : List α → ℝ),
    shSum [s] (List.replicate k s) f = (k + 1) * f (List.replicate (k + 1) s)
  | 0, f => by simp
  | k + 1, f => by
    have h := shSum_single_self s k fun x => f (s :: x)
    rw [List.replicate_succ, shSum_cons_cons, shSum_nil_left, h]
    simp only [List.replicate_succ]
    push_cast
    ring

/-- `φ (sᵏ⁺¹) = 0`. -/
theorem shuffleHom_replicate {φ : List α → ℝ} {s : α} (h : ∀ u v, φ u * φ v = shSum u v φ)
    (hs : φ [s] = 0) (k : ℕ) : φ (List.replicate (k + 1) s) = 0 := by
  have h1 := h [s] (List.replicate k s)
  rw [hs, zero_mul, shSum_single_self] at h1
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  exact (mul_eq_zero.1 h1.symm).resolve_left this

/-- **Removal of the leading letters `s`.** -/
theorem shuffleHom_replicate_append {φ : List α → ℝ} {s : α}
    (h : ∀ u v, φ u * φ v = shSum u v φ) (hs : φ [s] = 0) (c : α) : ∀ (k : ℕ) (v : List α),
    φ (List.replicate k s ++ c :: v) =
      (-1) ^ k * shSum (List.replicate k s) v fun x => φ (c :: x)
  | 0, v => by simp
  | k + 1, v => by
    have h1 := h [s] (List.replicate k s ++ c :: v)
    rw [hs, zero_mul, shSum_single_append] at h1
    simp only [shuffleHom_replicate_append h hs c k] at h1
    rw [shSum_mul, shSum_single_replicate] at h1
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    refine mul_left_cancel₀ h2 ?_
    rw [pow_succ]
    linear_combination -h1

variable [DecidableEq α]

/-- The combination of words that replaces `sᵏ · w`. -/
def regLeadAux (s : α) : ℕ → List α → List (ℤ × List α)
  | k, [] => if k = 0 then [(1, [])] else []
  | k, c :: w =>
    if c = s then regLeadAux s (k + 1) w
    else (shuffle (List.replicate k s) w).map fun x => ((-1) ^ k, c :: x)

/-- The combination without leading letters `s` that replaces the word `w`. -/
def regLead (s : α) (w : List α) : List (ℤ × List α) := regLeadAux s 0 w

/-- The combination without trailing letters `s` that replaces the word `w`. -/
def regTrail (s : α) (w : List α) : List (ℤ × List α) :=
  (regLead s w.reverse).map fun r => (r.1, r.2.reverse)

theorem sum_regLeadAux {φ : List α → ℝ} {s : α} (h : ∀ u v, φ u * φ v = shSum u v φ)
    (hs : φ [s] = 0) : ∀ (w : List α) (k : ℕ),
    ((regLeadAux s k w).map fun r => (r.1 : ℝ) * φ r.2).sum = φ (List.replicate k s ++ w)
  | [], 0 => by simp [regLeadAux]
  | [], k + 1 => by
    rw [List.append_nil, shuffleHom_replicate h hs]
    simp [regLeadAux]
  | c :: w, k => by
    by_cases hc : c = s
    · rw [regLeadAux, ite_eq_left hc, sum_regLeadAux h hs w (k + 1), hc]
      congr 1
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    · rw [regLeadAux, ite_eq_right hc, shuffleHom_replicate_append h hs, ← shSum_mul, shSum,
        List.map_map]
      refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
      simp

/-- **Leading letters.** -/
theorem sum_regLead {φ : List α → ℝ} {s : α} (h : ∀ u v, φ u * φ v = shSum u v φ)
    (hs : φ [s] = 0) (w : List α) :
    ((regLead s w).map fun r => (r.1 : ℝ) * φ r.2).sum = φ w := by
  simpa [regLead] using sum_regLeadAux h hs w 0

theorem head_ne_of_mem_regLeadAux {s : α} : ∀ {w : List α} {k : ℕ} {r : ℤ × List α},
    r ∈ regLeadAux s k w → r.2.head? ≠ some s
  | [], k, r, hr => by
    by_cases hk : k = 0
    · simp only [regLeadAux, hk, ↓reduceIte, List.mem_singleton] at hr
      simp [hr]
    · simp [regLeadAux, hk] at hr
  | c :: w, k, r, hr => by
    by_cases hc : c = s
    · rw [regLeadAux, ite_eq_left hc] at hr
      exact head_ne_of_mem_regLeadAux hr
    · rw [regLeadAux, ite_eq_right hc] at hr
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
      simpa using hc

theorem head_ne_of_mem_regLead {s : α} {w : List α} {r : ℤ × List α} (hr : r ∈ regLead s w) :
    r.2.head? ≠ some s := head_ne_of_mem_regLeadAux hr

/-! ### Trailing letters -/

omit [DecidableEq α] in
/-- The recursion of the shuffle product at the last letters. -/
theorem shSum_concat (a b : α) : ∀ (u v : List α) (f : List α → ℝ),
    shSum (u ++ [a]) (v ++ [b]) f =
      shSum u (v ++ [b]) (fun x => f (x ++ [a])) + shSum (u ++ [a]) v fun x => f (x ++ [b])
  | [], [], f => by simp [shSum_cons_cons, add_comm]
  | [], c :: v, f => by
    have h := shSum_concat a b [] v fun x => f (c :: x)
    simp only [List.nil_append, List.cons_append, shSum_cons_cons, shSum_nil_left] at h ⊢
    rw [h]
    ring
  | c :: u, [], f => by
    have h := shSum_concat a b u [] fun x => f (c :: x)
    simp only [List.nil_append, List.cons_append, shSum_cons_cons, shSum_nil_right] at h ⊢
    rw [h]
    ring
  | c :: u, d :: v, f => by
    have h1 := shSum_concat a b u (d :: v) fun x => f (c :: x)
    have h2 := shSum_concat a b (c :: u) v fun x => f (d :: x)
    simp only [List.cons_append, shSum_cons_cons] at h1 h2 ⊢
    rw [h1, h2]
    ring
termination_by u v => u.length + v.length

omit [DecidableEq α] in
/-- Reversal is compatible with the shuffle product. -/
theorem shSum_reverse : ∀ (u v : List α) (f : List α → ℝ),
    shSum u.reverse v.reverse f = shSum u v fun x => f x.reverse
  | [], v, f => by simp
  | a :: u, [], f => by simp
  | a :: u, b :: v, f => by
    have h1 := shSum_reverse u (b :: v) fun x => f (x ++ [a])
    have h2 := shSum_reverse (a :: u) v fun x => f (x ++ [b])
    simp only [List.reverse_cons] at h1 h2 ⊢
    rw [shSum_concat, h1, h2, shSum_cons_cons]
    simp only [List.reverse_cons]
termination_by u v => u.length + v.length

/-- **Trailing letters.** -/
theorem sum_regTrail {φ : List α → ℝ} {s : α} (h : ∀ u v, φ u * φ v = shSum u v φ)
    (hs : φ [s] = 0) (w : List α) :
    ((regTrail s w).map fun r => (r.1 : ℝ) * φ r.2).sum = φ w := by
  have h1 := sum_regLead (φ := fun x => φ x.reverse) (s := s)
    (fun u v => by rw [h, shSum_reverse]) (by simpa using hs) w.reverse
  rw [List.reverse_reverse] at h1
  rw [← h1, regTrail, List.map_map]
  rfl

theorem getLast_ne_of_mem_regTrail {s : α} {w : List α} {r : ℤ × List α}
    (hr : r ∈ regTrail s w) : r.2.getLast? ≠ some s := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  rw [List.getLast?_reverse]
  exact head_ne_of_mem_regLead hx

omit [DecidableEq α] in
/-- The last letter of a shuffle is the last letter of one of the two words. -/
theorem getLast_ne_of_mem_shuffle {c : α} : ∀ {u v w : List α}, w ∈ shuffle u v →
    u.getLast? ≠ some c → v.getLast? ≠ some c → w.getLast? ≠ some c
  | [], v, w, hw, _, hv => by
    rw [shuffle_nil_left, List.mem_singleton] at hw
    rwa [hw]
  | a :: u, [], w, hw, hu, _ => by
    rw [shuffle_nil_right, List.mem_singleton] at hw
    rwa [hw]
  | a :: u, b :: v, w, hw, hu, hv => by
    have key : ∀ {d : α} {x y : List α}, (d :: y).getLast? ≠ some c →
        (y.getLast? ≠ some c → x.getLast? ≠ some c) → x ≠ [] → (d :: x).getLast? ≠ some c := by
      intro d x y h1 h2 hx
      obtain ⟨e, x, rfl⟩ := List.exists_cons_of_ne_nil hx
      rw [List.getLast?_cons_cons]
      refine h2 ?_
      cases y with
      | nil => simp
      | cons e' y => rwa [List.getLast?_cons_cons] at h1
    rw [shuffle_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · refine key hu (fun h => getLast_ne_of_mem_shuffle hx h hv) fun h => ?_
      have h1 := length_of_mem_shuffle hx
      simp only [h, List.length_nil, List.length_cons] at h1
      omega
    · refine key hv (fun h => getLast_ne_of_mem_shuffle hx hu h) fun h => ?_
      have h1 := length_of_mem_shuffle hx
      simp only [h, List.length_nil, List.length_cons] at h1
      omega
termination_by u v => u.length + v.length

/-- Removing trailing letters `s` does not create a new first letter other than `s`. -/
theorem head_ne_of_mem_regTrail {s c : α} (hc : c ≠ s) {w : List α} (hw : w.head? ≠ some c)
    {r : ℤ × List α} (hr : r ∈ regTrail s w) : r.2.head? ≠ some c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  rw [List.head?_reverse]
  have key : ∀ {w : List α} {k : ℕ} {r : ℤ × List α}, r ∈ regLeadAux s k w →
      w.getLast? ≠ some c → r.2.getLast? ≠ some c := by
    intro w
    induction w with
    | nil =>
      intro k r hr _
      by_cases hk : k = 0
      · simp only [regLeadAux, hk, ↓reduceIte, List.mem_singleton] at hr
        simp [hr]
      · simp [regLeadAux, hk] at hr
    | cons d w ih =>
      intro k r hr hl
      have hl' : w.getLast? ≠ some c := by
        cases w with
        | nil => simp
        | cons e w => rwa [List.getLast?_cons_cons] at hl
      by_cases hd : d = s
      · rw [regLeadAux, ite_eq_left hd] at hr
        exact ih hr hl'
      · rw [regLeadAux, ite_eq_right hd] at hr
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
        have h1 : x.getLast? ≠ some c := by
          refine getLast_ne_of_mem_shuffle hx (fun h => ?_) hl'
          exact hc (List.eq_of_mem_replicate (List.mem_of_getLast? h))
        cases x with
        | nil =>
          have h0 : w = [] := by
            have := length_of_mem_shuffle hx
            simp only [List.length_nil, List.length_replicate] at this
            exact List.length_eq_zero_iff.1 (by omega)
          simpa [h0] using hl
        | cons e x => rwa [List.getLast?_cons_cons]
  exact key hx (by rwa [List.getLast?_reverse])

end QED.Polylog

end
