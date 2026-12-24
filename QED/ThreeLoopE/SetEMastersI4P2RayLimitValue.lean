/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayLimitSector
public import QED.ThreeLoopE.SetEMastersI4P2RayLimitConstants

/-!
# Set (e), master I₄: computable endpoint expansions of the sector words

The function `i4RayLimit` computes the logarithmic polynomial of a sector
word at the lower ray, with rational coefficients in `π ^ 2` and `ζ(3)`.
It is correct for all words of length at most four.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

open QED.Polylog.HPL (Letter)
open I4RayLogPoly

variable {α β R : Type*}

/-- The pure logarithm `(κ log) ^ n / n!` on the words in the letters `S`. -/
def i4RayLog (S : α → Bool) (κ : ℚ) (w : List α) : I4RayLogPoly :=
  if w.all S then ⟨[(κ ^ w.length / w.length.factorial, w.length, 0, 0)]⟩ else 0

/-- The computable form of `i4LimStage`. -/
def i4RayStage (n : ℕ) (k : α → I4LimKind) (P : List α → I4RayLogPoly) :
    List α → I4RayLogPoly :=
  i4LimConv (i4RayLog (fun e => (k e).isNear) (-((n : ℚ) + 1)))
    (i4LimConv (i4LimPull Letter.zero Letter.one (fun e => (k e).lowCoeff)
        (fun e => (k e).negCoeff) i4RayEndpoint)
      (i4LimConv (i4RayLog (fun e => (k e).isLow) ((n : ℚ) + 1)) P))

/-- The computable form of `i4LimFold`. -/
def i4RayFold : ℕ → List (α → I4LimKind) → List α → I4RayLogPoly
  | _, [] => i4RayLog (fun _ => false) 0
  | n, k :: ks => i4RayStage n k (i4RayFold (n + 1) ks)

/-- The logarithmic polynomial of a sector word at the lower ray. -/
def i4RayLimit (j : I4ReciprocalSector) : List I4OuterRoot → I4RayLogPoly :=
  i4LimConv (i4LimRev (i4RayFold 0 j.finishScales) [])
    (i4LimConv (i4LimPull Letter.zero Letter.one (fun e => (j.limitKind e).lowCoeff)
        (fun e => (j.limitKind e).mergeCoeff) i4RayEndpoint)
      (i4RayFold 0 j.startScales))

private theorem i4_ray_log_value (S : α → Bool) (κ : ℚ) (w : List α) :
    (i4RayLog S κ w).toPoly = i4LimLog S (κ : ℝ) w := by
  unfold i4RayLog
  split_ifs with h
  · rw [i4_lim_log_of_all (List.all_eq_true.mp h)]
    simp only [toPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termPoly,
      pow_zero, mul_one, add_zero, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    push_cast
    rw [div_eq_inv_mul]
  · obtain ⟨e, he, hS⟩ : ∃ e ∈ w, S e = false := by simpa using h
    rw [i4_lim_log_of_mem he hS, toPoly_zero]

private theorem i4_lim_pull_congr [Add R] [Mul R] (b₀ b₁ : β) (p q : α → R) {f g : List β → R}
    {w : List α} (h : ∀ u, u.length = w.length → f u = g u) :
    i4LimPull b₀ b₁ p q f w = i4LimPull b₀ b₁ p q g w := by
  induction w generalizing f g with
  | nil => exact h [] rfl
  | cons a w ih =>
    simp only [i4LimPull]
    rw [ih fun u hu => h (b₀ :: u) (by simp [hu]), ih fun u hu => h (b₁ :: u) (by simp [hu])]

private theorem i4_lim_rev_congr [Neg R] {f g : List α → R} {v w : List α}
    (h : ∀ u, u.length = v.length + w.length → f u = g u) :
    i4LimRev f v w = i4LimRev g v w := by
  induction w generalizing v with
  | nil => exact h v rfl
  | cons a w ih =>
    simp only [i4LimRev]
    rw [ih fun u hu => h u (by simp only [List.length_cons] at hu ⊢; omega)]

private theorem i4_ray_conv_value {f g : List α → I4RayLogPoly} {F G : List α → Polynomial ℝ}
    {N : ℕ} (hf : ∀ u, u.length ≤ N → (f u).toPoly = F u)
    (hg : ∀ u, u.length ≤ N → (g u).toPoly = G u) (w : List α) (hw : w.length ≤ N) :
    (i4LimConv f g w).toPoly = i4LimConv F G w := by
  rw [i4_lim_conv_hom toPoly_add toPoly_mul]
  exact i4_lim_conv_congr (fun u hu => hf u (hu.trans hw)) fun u hu => hg u (hu.trans hw)

private theorem i4_ray_pull_value {p q : α → I4RayLogPoly} {p' q' : α → ℝ}
    (hp : ∀ e, (p e).toPoly = C (p' e)) (hq : ∀ e, (q e).toPoly = C (q' e))
    (w : List α) (hw : w.length ≤ 4) :
    (i4LimPull Letter.zero Letter.one p q i4RayEndpoint w).toPoly =
      i4LimPull Letter.zero Letter.one (fun e => C (p' e)) (fun e => C (q' e))
        (fun u => C (i4OuterTwoRootEndpoint Letter.zero Letter.one u)) w := by
  rw [i4_lim_pull_hom toPoly_add toPoly_mul, _root_.funext hp, _root_.funext hq]
  exact i4_lim_pull_congr _ _ _ _ fun u hu => i4_ray_endpoint_value (hu.trans_le hw)

private theorem i4_ray_low_value (k : I4LimKind) :
    (k.lowCoeff : I4RayLogPoly).toPoly = C (k.lowCoeff : ℝ) := by
  cases k <;> simp [I4LimKind.lowCoeff, toPoly_zero, toPoly_one]

private theorem i4_ray_merge_value (k : I4LimKind) :
    (k.mergeCoeff : I4RayLogPoly).toPoly = C (k.mergeCoeff : ℝ) := by
  cases k <;> simp [I4LimKind.mergeCoeff, toPoly_zero, toPoly_one]

private theorem i4_ray_neg_value (k : I4LimKind) :
    (k.negCoeff : I4RayLogPoly).toPoly = C (k.negCoeff : ℝ) := by
  cases k <;> simp [I4LimKind.negCoeff, toPoly_zero, toPoly_one, toPoly_neg]

private theorem i4_ray_fold_value (n : ℕ) (ks : List (α → I4LimKind)) (w : List α)
    (hw : w.length ≤ 4) :
    (i4RayFold n ks w).toPoly = i4LimFold Letter.zero Letter.one n ks w := by
  induction ks generalizing n w with
  | nil =>
    change (i4RayLog (fun _ => false) 0 w).toPoly = i4LimLog (fun _ => false) 0 w
    rw [i4_ray_log_value, Rat.cast_zero]
  | cons k ks ih =>
    refine i4_ray_conv_value (fun u _ => ?_) (i4_ray_conv_value (i4_ray_pull_value
      (fun e => i4_ray_low_value (k e)) fun e => i4_ray_neg_value (k e))
      (i4_ray_conv_value (fun u _ => ?_) (ih (n + 1)))) w hw
    · rw [i4_ray_log_value]
      push_cast
      rfl
    · rw [i4_ray_log_value]
      push_cast
      rfl

/-- The computable polynomial is the endpoint polynomial to length four. -/
theorem i4_ray_limit_value (j : I4ReciprocalSector) {w : List I4OuterRoot} (hw : w.length ≤ 4) :
    (i4RayLimit j w).toPoly = i4RayLimitPoly j w := by
  refine i4_ray_conv_value (fun u hu => ?_) (i4_ray_conv_value (i4_ray_pull_value
    (fun e => i4_ray_low_value _) fun e => i4_ray_merge_value _)
    (i4_ray_fold_value 0 j.startScales)) w hw
  rw [i4_lim_rev_hom toPoly_neg]
  exact i4_lim_rev_congr fun v hv => i4_ray_fold_value 0 j.finishScales v
    (hv.trans_le (by simpa using hu))

/-- **Endpoint expansion with computable polynomial**, in the ray parameter. -/
theorem i4_ray_limit (j : I4ReciprocalSector) {w : List I4OuterRoot} (hw : w.length ≤ 4) :
    I4OuterLogExpansion (𝓝[>] 0) (i4OuterSectorGPL j w) (i4RayLimit j w).toPoly := by
  rw [i4_ray_limit_value j hw]
  exact i4_ray_limit_poly j w

/-- **Endpoint expansion with computable polynomial**, in the harmonic coordinate. -/
theorem i4_ray_limit_half_map (j : I4ReciprocalSector) {w : List I4OuterRoot}
    (hw : w.length ≤ 4) :
    I4OuterLogExpansion (𝓝[>] 0) (fun x => i4OuterSectorGPL j w (i4OuterHalfMap x))
      (i4RayLimit j w).toPoly :=
  i4_outer_log_expansion_half_map (i4_ray_limit j hw)

end QED.ThreeLoopE

end
