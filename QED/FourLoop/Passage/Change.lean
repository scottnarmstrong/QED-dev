/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.Orders
public import QED.FourLoop.SetThree.Num.FiniteStep

/-!
# Change of the functions of a system near `d = 4`

The functions `F` satisfy a system `F' = A F`, where `A` and `F` may have poles at `d = 4`. New
functions `G = T F` are bounded for `d → 4`. If `T' + T A = B T` up to an error which compensates
the poles of `F`, then the limits of `G` solve the system with the matrix `B`. No equation for the
derivatives of `G` has to be known before, and `G = T F` is needed only up to a small error.

* `OldSystem`, `OldSystem.congr`: the system for `F`; its matrix may be truncated;
* `Change`: the identity between the matrices, with the needed orders in `d - 4`;
* `solution_of_change`: **the coefficients of the new functions solve the new system**;
* `matrix_of_sum`: a matrix which is a polynomial in `d - 4` has an expansion.
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set Matrix Asymptotics
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims toFour_pos tendsto_sub_four Near Small BigO)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {F r : ℝ → ℝ → κ → ℝ}
  {A A' : ℝ → ℝ → Matrix κ κ ℝ} {G : ℝ → ℝ → ι → ℝ} {T T' : ℝ → ℝ → Matrix ι κ ℝ}
  {B : ℝ → ℝ → Matrix ι ι ℝ} {An : ℕ → ℝ → Matrix ι ι ℝ} {g : ℕ → ℝ → ι → ℝ} {p c : κ → ℕ}
  {bad : Finset ℝ} {K : ℕ}

/-- **The system for the old functions**: `F' = A F + r`. The matrix may have poles at `d = 4`. The
remainder `j` is smaller than `(d - 4) ^ c j`, and `F k` has a pole of the order at most `p k`. -/
structure OldSystem (F r : ℝ → ℝ → κ → ℝ) (A : ℝ → ℝ → Matrix κ κ ℝ) (p c : κ → ℕ)
    (bad : Finset ℝ) : Prop where
  deriv : Near bad fun d x => HasDerivAt (F d) (A d x *ᵥ F d x + r d x) x
  rest : ∀ j, Small bad fun d x => r d x j / (d - 4) ^ c j
  pole : ∀ k, BigO bad (-(p k : ℤ)) fun d x => F d x k

/-- **The identity between the matrices.** The matrix `T` has the derivative `T'`, and its entry
`T i j` has a pole of the order at most `c j - K`. The error of the identity in the column `k` has
the order `p k + K + 1`. -/
structure Change (T T' : ℝ → ℝ → Matrix ι κ ℝ) (A : ℝ → ℝ → Matrix κ κ ℝ)
    (B : ℝ → ℝ → Matrix ι ι ℝ) (p c : κ → ℕ) (K : ℕ) (bad : Finset ℝ) : Prop where
  deriv : ∀ i j, Near bad fun d x => HasDerivAt (fun y => T d y i j) (T' d x i j) x
  rest : ∀ i j, BigO bad ((K : ℤ) - c j) fun d x => T d x i j
  eqn : ∀ i k, BigO bad ((p k : ℤ) + K + 1) fun d x =>
    (T' d x + T d x * A d x - B d x * T d x) i k

/-! ### Orders in `d - 4` -/

theorem small_div_le {f : ℝ → ℝ → ℝ} (h : Small bad fun d x => f d x / (d - 4) ^ K) {n : ℕ}
    (hn : n ≤ K) : Small bad fun d x => f d x / (d - 4) ^ n := by
  intro x₀ h0 h1
  have h2 := (h x₀ h0 h1).mul ((tendsto_sub_four x₀).pow (K - n))
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [toFour_pos x₀] with p hp
  have h3 := hp.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, pow_add]
  field_simp

/-- A product of the order `n + 1` is smaller than `(d - 4) ^ n`. -/
theorem small_div_of_bigO {f : ℝ → ℝ → ℝ} {n : ℕ} (h : BigO bad ((n : ℤ) + 1) f) :
    Small bad fun d x => f d x / (d - 4) ^ n := by
  have h1 : BigO bad (-(n : ℤ)) fun d _ => ((d - 4) ^ n)⁻¹ := fun x₀ _ _ =>
    ⟨1, (toFour_pos x₀).mono fun p hp => by
      rw [abs_of_pos (inv_pos.2 (pow_pos hp n)), one_mul, _root_.zpow_neg, zpow_natCast]⟩
  have h2 := h.mul h1
  exact h2.small (by omega)

/-- A remainder smaller than `(d - 4) ^ a` times a function of the order `K - a`. -/
theorem small_mul_div {f t : ℝ → ℝ → ℝ} {a : ℕ} (h : Small bad fun d x => f d x / (d - 4) ^ a)
    (ht : BigO bad ((K : ℤ) - a) t) : Small bad fun d x => t d x * f d x / (d - 4) ^ K := by
  intro x₀ h0 h1
  obtain ⟨C, hC⟩ := ht x₀ h0 h1
  have h2 := (h x₀ h0 h1).norm.mul_const C
  rw [norm_zero, zero_mul] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hC, toFour_pos x₀] with p e1 e2
  have h3 : p.1 - 4 ≠ 0 := e2.ne'
  rw [zpow_sub₀ h3, zpow_natCast, zpow_natCast] at e1
  have h4 := pow_pos e2 K
  have h5 := pow_pos e2 a
  rw [norm_div, norm_mul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg h4.le,
    Real.norm_of_nonneg h5.le, div_le_iff₀ h4]
  calc |t p.1 p.2| * ‖f p.1 p.2‖ ≤ C * ((p.1 - 4) ^ K / (p.1 - 4) ^ a) * ‖f p.1 p.2‖ :=
        mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
    _ = _ := by field_simp

omit [Fintype κ] in
theorem small_sum_div {s : Finset κ} {f : κ → ℝ → ℝ → ℝ}
    (h : ∀ j ∈ s, Small bad fun d x => f j d x / (d - 4) ^ K) :
    Small bad fun d x => (∑ j ∈ s, f j d x) / (d - 4) ^ K := by
  simp only [Finset.sum_div]
  exact Small.sum h

/-- A row of the order `p k + K + 1` applied to the old functions is smaller than `(d - 4) ^ K`. -/
theorem small_row {t : ℝ → ℝ → κ → ℝ} (hp : ∀ k, BigO bad (-(p k : ℤ)) fun d x => F d x k)
    (ht : ∀ k, BigO bad ((p k : ℤ) + K + 1) fun d x => t d x k) :
    Small bad fun d x => (t d x ⬝ᵥ F d x) / (d - 4) ^ K := by
  refine small_sum_div (f := fun k d x => t d x k * F d x k) fun k _ => small_div_of_bigO ?_
  have h := (ht k).mul (hp k)
  rwa [show (p k : ℤ) + K + 1 + -(p k : ℤ) = K + 1 by ring] at h

/-! ### The system -/

/-- **The matrix of the old system may be truncated.** The error of the entry `(j, k)` has the
order `p k + c j + 1`. -/
theorem OldSystem.congr (h : OldSystem F r A p c bad)
    (hA : ∀ j k, BigO bad ((p k : ℤ) + c j + 1) fun d x => A d x j k - A' d x j k) :
    OldSystem F (fun d x => r d x + (A d x - A' d x) *ᵥ F d x) A' p c bad where
  deriv := h.deriv.mono fun d x h1 => h1.congr_deriv (by rw [sub_mulVec]; abel)
  rest j := by
    refine ((h.rest j).add (small_row (t := fun d x k => A d x j k - A' d x j k) h.pole
      (hA j))).congr fun x₀ _ _ => Eventually.of_forall fun p => (add_div _ _ _).symm
  pole := h.pole

/-- The system for `T F`. -/
theorem OldSystem.change {o : ι → ℕ} (old : OldSystem F r A p c bad)
    (ch : Change T T' A B p c K bad) (le : ∀ i, o i ≤ K)
    (matrix : ∀ i j, ∀ n ≤ o i, ∀ x₀, 0 < x₀ → x₀ ∉ bad → Tendsto (fun p : ℝ × ℝ =>
      expRem (p.1 - 4) (fun l => An l p.2 i j) (B p.1 p.2 i j) n) (toFour ×ˢ 𝓝 x₀)
        (𝓝 (An n x₀ i j)))
    (cont : ∀ i j, ∀ n ≤ o i, ∀ x₀, 0 < x₀ → x₀ ∉ bad → ContinuousAt (fun x => An n x i j) x₀) :
    SystemTo (fun d x => T d x *ᵥ F d x) (fun d x =>
      (T' d x + T d x * A d x - B d x * T d x) *ᵥ F d x + T d x *ᵥ r d x) B An o bad where
  deriv x₀ h0 h1 := by
    have h2 : ∀ᶠ q : ℝ × ℝ in toFour ×ˢ 𝓝 x₀, ∀ i j,
        HasDerivAt (fun y => T q.1 y i j) (T' q.1 q.2 i j) q.2 :=
      eventually_all.2 fun i => eventually_all.2 fun j => ch.deriv i j x₀ h0 h1
    filter_upwards [h2, old.deriv x₀ h0 h1] with q h3 h4
    have h5 : HasDerivAt (fun y => T q.1 y *ᵥ F q.1 y) (T' q.1 q.2 *ᵥ F q.1 q.2 +
        T q.1 q.2 *ᵥ (A q.1 q.2 *ᵥ F q.1 q.2 + r q.1 q.2)) q.2 := by
      refine hasDerivAt_pi.2 fun i => ?_
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (h3 i j).mul (hasDerivAt_pi.1 h4 j)).congr_deriv ?_
      simp only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib]
    refine h5.congr_deriv ?_
    rw [sub_mulVec, add_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    abel
  rest i := by
    refine small_div_le (K := K) ?_ (le i)
    refine ((small_row (t := fun d x k => (T' d x + T d x * A d x - B d x * T d x) i k) old.pole
      (ch.eqn i)).add (small_sum_div (s := Finset.univ) (f := fun j d x => T d x i j * r d x j)
        fun j _ => small_mul_div (old.rest j) (ch.rest i j))).congr
          fun x₀ _ _ => Eventually.of_forall fun p => (add_div _ _ _).symm
  matrix := matrix
  cont := cont

theorem expRem_sub (h : ℝ) (α : ℕ → ℝ) (u v : ℝ) (n : ℕ) :
    expRem h α u n = expRem h α v n - (v - u) / h ^ n := by
  have h1 := expRem_add h α (fun _ => 0) v (u - v) n
  simp only [add_zero, add_sub_cancel] at h1
  rw [h1, expRem_zero]
  ring

/-- **The coefficients of the new functions solve the new system.** The functions `G` are `T F` up
to errors smaller than `(d - 4) ^ K`, so `G` may consist of functions whose expressions by `F` are
known only up to such errors. The other hypotheses are those of `Expansion.solution`. -/
theorem solution_of_change {o : ι → ℕ} {e : Ord o → ℝ → ℝ} {m : Ord o → Ord o → ℝ → ℝ}
    (hG : Expansion G K g) (old : OldSystem F r A p c bad) (ch : Change T T' A B p c K bad)
    (near : ∀ i, Small bad fun d x => (G d x i - (T d x *ᵥ F d x) i) / (d - 4) ^ K)
    (le : ∀ i, o i ≤ K)
    (matrix : ∀ i j, ∀ n ≤ o i, ∀ x₀, 0 < x₀ → x₀ ∉ bad → Tendsto (fun p : ℝ × ℝ =>
      expRem (p.1 - 4) (fun l => An l p.2 i j) (B p.1 p.2 i j) n) (toFour ×ˢ 𝓝 x₀)
        (𝓝 (An n x₀ i j)))
    (cont : ∀ i j, ∀ n ≤ o i, ∀ x₀, 0 < x₀ → x₀ ∉ bad → ContinuousAt (fun x => An n x i j) x₀)
    (coeffs : Coeffs e m bad) (mat_eq : ∀ x, 0 < x → x ∉ bad → mat e m x = blockMat o An x)
    (closed : ∀ i j a, o j + a < o i → ∀ x, 0 < x → x ∉ bad → An a x i j = 0) :
    Solution e m (coefs o g) := by
  refine solution_of_lim (fun n hn i x₀ h0 h1 => ?_) hG.smooth (old.change ch le matrix cont) le
    coeffs mat_eq closed
  have h2 := (hG.lim n hn i x₀ h0).sub (small_div_le (near i) hn x₀ h0 h1)
  rw [sub_zero] at h2
  exact h2.congr fun p => (expRem_sub _ _ _ _ n).symm

omit [Fintype ι] in
/-- **A matrix which is a polynomial in `d - 4`** has the expansion with its coefficients. -/
theorem matrix_of_sum {M : ℕ}
    (hB : ∀ d x, B d x = ∑ n ∈ Finset.range (M + 1), (d - 4) ^ n • An n x)
    (hc : ∀ i j, ∀ n ≤ M, ∀ x₀, 0 < x₀ → x₀ ∉ bad → ContinuousAt (fun x => An n x i j) x₀) :
    ∀ i j, ∀ n ≤ M, ∀ x₀, 0 < x₀ → x₀ ∉ bad → Tendsto (fun p : ℝ × ℝ =>
      expRem (p.1 - 4) (fun l => An l p.2 i j) (B p.1 p.2 i j) n) (toFour ×ˢ 𝓝 x₀)
        (𝓝 (An n x₀ i j)) := by
  intro i j n hn x₀ h0 h1
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h2 : Tendsto (fun p : ℝ × ℝ => ∑ l ∈ Finset.range (q + 1), (p.1 - 4) ^ l *
      An (n + l) p.2 i j) (toFour ×ˢ 𝓝 x₀) (𝓝 (An n x₀ i j)) := by
    have h3 := tendsto_finsetSum (Finset.range (q + 1)) fun l hl =>
      ((tendsto_sub_four x₀).pow l).mul ((hc i j (n + l) (by
        have := Finset.mem_range.1 hl; omega) x₀ h0 h1).tendsto.comp (tendsto_snd (f := toFour)))
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun l _ => by
      rw [zero_pow (Nat.succ_ne_zero l), zero_mul]] at h3
    simpa using h3
  refine h2.congr' ?_
  filter_upwards [toFour_pos x₀] with p hp
  rw [hB, Matrix.sum_apply, add_assoc, Finset.sum_range_add _ n (q + 1)]
  simp only [Matrix.smul_apply, smul_eq_mul, pow_add, mul_assoc]
  rw [← Finset.mul_sum]
  exact (expRem_eq hp.ne' (fun l => An l p.2 i j) n _).symm

theorem toFour_ne : ∀ᶠ d : ℝ in toFour, d - 4 ≠ 0 :=
  toFour_dims.mono fun _ hd => (sub_pos.2 hd.1).ne'

end QED.FourLoop.Passage
