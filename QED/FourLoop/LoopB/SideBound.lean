/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.Number

/-!
# Bounds of combinations of labels from bounds of the labels

A function of the system may be a sum of labels with polynomials in `x` and `d - 4` as coefficients.
At `d = 4` only the terms `c * x ^ i` without a power of `d - 4` count. If each label `κ` has the
bound `B κ * x ^ (-n κ)` for `x ≥ 1` and `d` near `4`, the function has at `d = 4` the bound
`sideB B n S fun e => x ^ e`, the sum of all `|c| * B κ * x ^ (i - n κ)`.

* `abs_le_sideB`: this bound, for the lowest order in `d - 4`;
* `bounded_of_labels`: **the bounds of all functions on the legs of a row**, from finite sums at the
  ends of the legs.
-/

@[expose] public section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology Set
open QED.Algebra.RowCert QED.FourLoop.Passage
open QED.FourLoop.SetThree.Num (toFour)
open QED.FourLoop.LoopB.Families (sideVal_cons)

noncomputable section

/-- The terms of a polynomial without a power of `d - 4`. -/
def low (p : Poly) : Poly := p.filter fun t => t.2.1 == 0

/-- The sum of `|c| * B κ * f (i - n κ)` over the labels `κ` of `S` and the terms `c * x ^ i` of
their coefficients at `d = 4`. -/
def sideB (B : ℕ → ℝ) (n : ℕ → ℕ) (S : Side) (f : ℤ → ℝ) : ℝ :=
  (S.map fun u => B u.1 * ((low u.2).map fun t => |(t.2.2 : ℝ)| * f (t.1 - n u.1)).sum).sum

theorem eval_real (x y : ℝ) : ∀ p : Poly,
    Poly.eval (x : ℂ) (y : ℂ) p = ((p.map fun t => t.2.2 * x ^ t.1 * y ^ t.2.1).sum : ℝ)
  | [] => by simp [Poly.eval]
  | t :: p => by
    have h := eval_real x y p
    simp only [Poly.eval, List.map_cons, List.sum_cons] at h ⊢
    rw [h]
    push_cast
    ring

theorem abs_eval_le {x : ℝ} (hx : 0 ≤ x) : ∀ p : Poly,
    |(p.map fun t => t.2.2 * x ^ t.1 * (0 : ℝ) ^ t.2.1).sum| ≤
      ((low p).map fun t => |(t.2.2 : ℝ)| * x ^ t.1).sum
  | [] => by simp [low]
  | t :: p => by
    have h := abs_eval_le hx p
    rw [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans ?_
    by_cases ht : t.2.1 = 0
    · rw [low, List.filter_cons_of_pos (by simp [ht]), List.map_cons, List.sum_cons]
      refine add_le_add (le_of_eq ?_) h
      rw [ht, pow_zero, mul_one, abs_mul, abs_of_nonneg (pow_nonneg hx _)]
    · rw [low, List.filter_cons_of_neg (by simp [ht]), zero_pow ht, mul_zero, abs_zero, zero_add]
      exact h

/-- The real part of a combination of labels. -/
theorem re_sideVal (I : ℕ → ℂ) (x y : ℝ) : ∀ S : Side, (sideVal I x y S).re =
    (S.map fun u => (u.2.map fun t => t.2.2 * x ^ t.1 * y ^ t.2.1).sum * (I u.1).re).sum
  | [] => by simp [sideVal]
  | u :: S => by
    rw [sideVal_cons, Complex.add_re, re_sideVal I x y S, eval_real, Complex.re_ofReal_mul,
      List.map_cons, List.sum_cons]

theorem sideB_mono {B : ℕ → ℝ} {n : ℕ → ℕ} {f f' : ℤ → ℝ} : ∀ {S : Side},
    (∀ u ∈ S, 0 ≤ B u.1) → (∀ u ∈ S, ∀ t ∈ low u.2, f (t.1 - n u.1) ≤ f' (t.1 - n u.1)) →
      sideB B n S f ≤ sideB B n S f'
  | [], _, _ => le_rfl
  | u :: S, hB, h => by
    rw [sideB, sideB, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine add_le_add (mul_le_mul_of_nonneg_left (List.sum_le_sum fun t ht =>
      mul_le_mul_of_nonneg_left (h u List.mem_cons_self t ht) (abs_nonneg _))
        (hB u List.mem_cons_self)) (sideB_mono (fun v hv => hB v (List.mem_cons_of_mem _ hv))
          fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem sideB_mul (B : ℕ → ℝ) (n : ℕ → ℕ) (S : Side) (c : ℝ) :
    sideB B n S (fun _ => c) = sideB B n S (fun _ => 1) * c := by
  simp only [sideB, mul_one, List.sum_map_mul_right, ← mul_assoc]

variable {N : ℕ} {S : Fin N → Side} {g : ℕ → ℝ → Fin N → ℝ} {B : ℕ → ℝ} {n : ℕ → ℕ}

/-- **The bound of a function at `d = 4`** from the bounds of its labels near `d = 4`. -/
theorem abs_le_sideB (hg : Expansion (fam S fun _ => 0) 0 g) {x : ℝ} (hx : 0 < x) {i : Fin N}
    (hB : ∀ u ∈ S i, ∀ᶠ d in toFour, |(lab d x u.1).re| ≤ B u.1 * x ^ (-(n u.1 : ℤ))) :
    |g 0 x i| ≤ sideB B n (S i) fun e => x ^ e := by
  have h1 := (hg.lim 0 le_rfl i x hx).comp (tendsto_single (y := x))
  have hy : Tendsto (fun d : ℝ => d - 4) toFour (𝓝 0) :=
    ((continuous_id.sub continuous_const).tendsto' (4 : ℝ) _ (sub_self _)).mono_left
      nhdsWithin_le_nhds
  let q (y : ℝ) (p : Poly) : ℝ := (p.map fun t => t.2.2 * x ^ t.1 * y ^ t.2.1).sum
  have hq (p : Poly) : Tendsto (fun d : ℝ => |q (d - 4) p|) toFour (𝓝 |q 0 p|) := by
    have h : Continuous fun y : ℝ => q y p := by
      induction p with
      | nil => exact continuous_const
      | cons t p ih =>
        simp only [q, List.map_cons, List.sum_cons] at ih ⊢
        fun_prop
    exact ((h.tendsto 0).comp hy).abs
  have h2 : ∀ T : Side, (∀ u ∈ T, u ∈ S i) → ∀ᶠ d in toFour,
      |(sideVal (lab d x) x ((d : ℂ) - 4) T).re| ≤
        (T.map fun u => |q (d - 4) u.2| * (B u.1 * x ^ (-(n u.1 : ℤ)))).sum := by
    intro T
    induction T with
    | nil => exact fun _ => .of_forall fun d => by simp [sideVal]
    | cons u T ih =>
      intro hT
      filter_upwards [ih fun v hv => hT v (List.mem_cons_of_mem _ hv),
        hB u (hT u List.mem_cons_self)] with d h3 h4
      have e1 : ((d : ℂ) - 4) = ((d - 4 : ℝ) : ℂ) := by push_cast; ring
      rw [e1] at h3 ⊢
      rw [sideVal_cons, Complex.add_re, eval_real, Complex.re_ofReal_mul, List.map_cons,
        List.sum_cons]
      refine (abs_add_le _ _).trans (add_le_add ?_ h3)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  have h5 : ∀ T : Side, Tendsto (fun d : ℝ =>
      (T.map fun u => |q (d - 4) u.2| * (B u.1 * x ^ (-(n u.1 : ℤ)))).sum) toFour
        (𝓝 (T.map fun u => |q 0 u.2| * (B u.1 * x ^ (-(n u.1 : ℤ)))).sum) := by
    intro T
    induction T with
    | nil => exact tendsto_const_nhds
    | cons u T ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((hq u.2).mul_const _).add ih
  refine (le_of_tendsto_of_tendsto h1.abs (h5 (S i)) ?_).trans ?_
  · filter_upwards [h2 (S i) fun u hu => hu] with d hd
    simpa [Function.comp_def, expRem, fam] using hd
  · refine List.sum_le_sum fun u hu => ?_
    obtain ⟨d, hd⟩ := (hB u hu).exists
    have h6 := (abs_nonneg _).trans hd
    refine (mul_le_mul_of_nonneg_right (abs_eval_le hx.le u.2) h6).trans_eq ?_
    rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    change _ = _ * (_ * x ^ ((t.1 : ℤ) - n u.1))
    rw [sub_eq_add_neg, zpow_add₀ hx.ne', zpow_natCast]
    ring

/-- **The bounds of the functions on the legs**, for the lowest order in `d - 4`. On a leg at finite
`x` each power of `x` is at most the larger one of its values at the two ends. -/
theorem bounded_of_labels (hg : Expansion (fam S fun _ => 0) 0 g)
    {W : RowData (Ord fun _ : Fin N => 0)} (h0 : 1 ≤ W.p 0) (hp : ∀ k < W.K, W.p k < W.p (k + 1))
    (hB : ∀ i, ∀ u ∈ S i, 0 ≤ B u.1)
    (hl : ∀ i, ∀ u ∈ S i, ∀ x : ℝ, 1 ≤ x → ∀ᶠ d in toFour,
      |(lab d x u.1).re| ≤ B u.1 * x ^ (-(n u.1 : ℤ)))
    (hfin : ∀ k < W.K, ∀ i,
      sideB B n (S i) (fun e => max (W.p k ^ e) (W.p (k + 1) ^ e)) ≤ W.B k ⟨i, 0⟩)
    (hfar : ∀ i, sideB B n (S i) (fun _ => 1) ≤ W.B W.K ⟨i, 0⟩)
    (hpow : ∀ i, ∀ u ∈ S i, ∀ t ∈ low u.2, (t.1 : ℤ) - n u.1 ≤ W.a ⟨i, 0⟩) :
    W.Bounded (coefs (fun _ => 0) g) := by
  have h1 : ∀ k ≤ W.K, 1 ≤ W.p k := by
    intro k
    induction k with
    | zero => exact fun _ => h0
    | succ k ih => exact fun h => (ih (by omega)).trans (hp k (by omega)).le
  rintro k hk x hx ⟨i, a, ha⟩
  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
  have h2 := h1 k hk
  have h3 : W.p k < x := by unfold RowData.leg at hx; split_ifs at hx; exacts [hx.1, hx]
  have h4 : 1 ≤ x := h2.trans h3.le
  have h5 : 0 < x := one_pos.trans_le h4
  refine (abs_le_sideB hg h5 fun u hu => hl i u hu x h4).trans ?_
  unfold RowData.bound
  split_ifs with h
  · rw [mul_one]
    refine (sideB_mono (hB i) fun u _ t _ => ?_).trans (hfin k h i)
    have h6 : x < W.p (k + 1) := by rw [RowData.leg, ite_eq_left h] at hx; exact hx.2
    rcases le_total 0 ((t.1 : ℤ) - n u.1) with h7 | h7
    · exact le_max_of_le_right (zpow_le_zpow_left₀ h7 h5.le h6.le)
    · refine le_max_of_le_left ?_
      obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat h7
      rw [hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have h8 : 0 < W.p k := one_pos.trans_le h2
      gcongr
  · obtain rfl : k = W.K := by omega
    refine (sideB_mono (hB i) (f' := fun _ => x ^ W.a ⟨i, 0⟩) fun u hu t ht =>
      zpow_le_zpow_right₀ h4 (hpow i u hu t ht)).trans ?_
    rw [sideB_mul]
    exact mul_le_mul_of_nonneg_right (hfar i) (zpow_nonneg h5.le _)

end

end QED.FourLoop.LoopB.Passage
