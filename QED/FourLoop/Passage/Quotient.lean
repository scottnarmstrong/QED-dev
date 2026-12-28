/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Limit
public import QED.FourLoop.Passage.Orders

/-!
# Expansions of quotients of polynomials in `d - 4`

The entries of the matrix of a system and of the row of a target are quotients `p / (q (d - 4) ^ κ)`
of polynomials in `x` and `d - 4`. The denominator `q` has at `d = 4` a zero of the order `ρ`. If
the coefficients of `p` are those of the product of `(d - 4) ^ κ * q` with a sum
`∑ l ≤ n, A l x * (d - 4) ^ l`, up to the order `κ + ρ + n`, then the remainder of the order `n` of
the quotient tends to `A n` (`tendsto_expRem_quot`). The hypotheses are finitely many identities
between polynomials in `x` (`tendsto_expRem_pol`, with a common denominator `e` of the `A l`).
-/

@[expose] public section

namespace QED.FourLoop.Passage

open Filter Topology Set
open QED.FourLoop.SetThree.Num (toFour toFour_pos tendsto_sub_four)

/-- Coefficients of a product with `y ^ κ`. -/
theorem sum_shift (q : ℕ → ℝ) (y : ℝ) {k N N' : ℕ} (hN : N + k ≤ N') (hq : ∀ a, N ≤ a → q a = 0) :
    ∑ t ∈ Finset.range N', (if k ≤ t then q (t - k) else 0) * y ^ t =
      y ^ k * ∑ a ∈ Finset.range N, q a * y ^ a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show N + k + r = k + (N + r) by omega, Finset.sum_range_add, Finset.sum_eq_zero, zero_add,
    Finset.sum_range_add _ N r, Finset.sum_eq_zero (s := Finset.range r), add_zero, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [ite_eq_left (Nat.le_add_right k a), Nat.add_sub_cancel_left, pow_add]
    ring
  · intro a _
    rw [ite_eq_left (Nat.le_add_right k _), Nat.add_sub_cancel_left, hq _ (Nat.le_add_right N a),
      zero_mul]
  · intro t ht
    rw [ite_eq_right (by have := Finset.mem_range.1 ht; omega), zero_mul]

/-- **The expansion of a quotient** whose numerator and denominator are polynomials in `d - 4` with
the coefficients `p t` and `q a`, functions of `x`. -/
theorem tendsto_expRem_quot {p q A : ℕ → ℝ → ℝ} {N ρ κ n : ℕ} {x₀ : ℝ}
    (hpc : ∀ t, ContinuousAt (p t) x₀) (hqc : ∀ a, ContinuousAt (q a) x₀)
    (hAc : ∀ l ≤ n, ContinuousAt (A l) x₀) (hp : ∀ t, N ≤ t → ∀ x, p t x = 0)
    (hq : ∀ a, N ≤ a → ∀ x, q a x = 0) (hρ : ∀ a < ρ, ∀ x, q a x = 0) (h0 : q ρ x₀ ≠ 0)
    (h : ∀ t ≤ κ + ρ + n, ∀ᶠ x in 𝓝 x₀, p t x =
      ∑ l ∈ Finset.range (n + 1), (if κ + l ≤ t then q (t - (κ + l)) x else 0) * A l x) :
    Tendsto (fun w : ℝ × ℝ => expRem (w.1 - 4) (fun l => A l w.2)
      ((∑ t ∈ Finset.range N, p t w.2 * (w.1 - 4) ^ t) /
        (∑ a ∈ Finset.range N, q a w.2 * (w.1 - 4) ^ a) / (w.1 - 4) ^ κ) n)
      (toFour ×ˢ 𝓝 x₀) (𝓝 (A n x₀)) := by
  have hy := tendsto_sub_four x₀
  have hsnd : Tendsto (fun w : ℝ × ℝ => w.2) (toFour ×ˢ 𝓝 x₀) (𝓝 x₀) := tendsto_snd
  -- the denominator without its zero
  have hQ : Tendsto (fun w : ℝ × ℝ => ∑ a ∈ Finset.range (N + 1), q (ρ + a) w.2 * (w.1 - 4) ^ a)
      (toFour ×ˢ 𝓝 x₀) (𝓝 (q ρ x₀)) := by
    have h1 := tendsto_finsetSum (Finset.range (N + 1)) fun a _ =>
      ((hqc (ρ + a)).tendsto.comp hsnd).mul (hy.pow a)
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun a _ => by
      rw [zero_pow (Nat.succ_ne_zero a), mul_zero]] at h1
    simpa using h1
  -- the difference of the numerators
  let C : ℕ → ℝ → ℝ := fun t x => p t x -
    ∑ l ∈ Finset.range (n + 1), (if κ + l ≤ t then q (t - (κ + l)) x else 0) * A l x
  have hC (t : ℕ) : ContinuousAt (C t) x₀ := (hpc t).sub (tendsto_finsetSum _ fun l hl => by
    refine Tendsto.mul ?_ (hAc l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))
    split_ifs
    exacts [hqc _, tendsto_const_nhds])
  have hD : Tendsto (fun w : ℝ × ℝ => (w.1 - 4) * ((∑ t ∈ Finset.range N,
      C (κ + ρ + n + 1 + t) w.2 * (w.1 - 4) ^ t) /
        ∑ a ∈ Finset.range (N + 1), q (ρ + a) w.2 * (w.1 - 4) ^ a)) (toFour ×ˢ 𝓝 x₀) (𝓝 0) := by
    have h1 := hy.mul ((tendsto_finsetSum (Finset.range N) fun t _ =>
      ((hC (κ + ρ + n + 1 + t)).tendsto.comp hsnd).mul (hy.pow t)).div hQ h0)
    rw [zero_mul] at h1
    exact h1
  have h2 := ((hAc n le_rfl).tendsto.comp hsnd).add hD
  rw [add_zero] at h2
  refine h2.congr' ?_
  have h3 : ∀ᶠ w : ℝ × ℝ in toFour ×ˢ 𝓝 x₀, ∀ t ∈ Finset.range (κ + ρ + n + 1), C t w.2 = 0 := by
    refine (Finset.eventually_all _).2 fun t ht => ?_
    have := h t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
    exact hsnd.eventually (this.mono fun x hx => sub_eq_zero.2 hx)
  filter_upwards [toFour_pos x₀, h3, hQ.eventually_ne h0] with w hw h3 h4
  obtain ⟨d, x⟩ := w
  generalize hh : d - 4 = y at hw h4
  simp only [Function.comp_apply] at h3 h4 ⊢
  have hw := hw.ne'
  have e1 : ∑ a ∈ Finset.range N, q a x * y ^ a =
      y ^ ρ * ∑ a ∈ Finset.range (N + 1), q (ρ + a) x * y ^ a := by
    have h5 : ∑ a ∈ Finset.range N, q a x * y ^ a =
        ∑ a ∈ Finset.range (ρ + (N + 1)), q a x * y ^ a :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => by
        rw [hq a (by simpa using ha) x, zero_mul]
    rw [h5, Finset.sum_range_add _ ρ (N + 1),
      Finset.sum_eq_zero fun a ha => by rw [hρ a (Finset.mem_range.1 ha) x, zero_mul], zero_add,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [pow_add]; ring
  have e2 : ∑ t ∈ Finset.range N, p t x * y ^ t =
      y ^ κ * (∑ a ∈ Finset.range N, q a x * y ^ a) * ∑ l ∈ Finset.range (n + 1), y ^ l * A l x +
        y ^ (κ + ρ + n + 1) * ∑ t ∈ Finset.range N, C (κ + ρ + n + 1 + t) x * y ^ t := by
    have e3 : ∑ t ∈ Finset.range (κ + ρ + n + 1 + N), C t x * y ^ t =
        ∑ t ∈ Finset.range N, p t x * y ^ t -
          y ^ κ * (∑ a ∈ Finset.range N, q a x * y ^ a) *
            ∑ l ∈ Finset.range (n + 1), y ^ l * A l x := by
      simp only [C, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_).symm
        rw [hp a (by simpa using ha) x, zero_mul]
      · simp only [Finset.sum_mul]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have h5 := sum_shift (fun a => q a x) y (k := κ + l) (N' := κ + ρ + n + 1 + N)
          (by have := Finset.mem_range.1 hl; omega) fun a ha => hq a ha x
        rw [show y ^ κ * (∑ a ∈ Finset.range N, q a x * y ^ a) * (y ^ l * A l x) =
          y ^ (κ + l) * (∑ a ∈ Finset.range N, q a x * y ^ a) * A l x by rw [pow_add]; ring, ← h5,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun t ht => by rw [h3 t ht, zero_mul],
      zero_add] at e3
    rw [eq_sub_iff_add_eq] at e3
    have e4 : y ^ (κ + ρ + n + 1) * ∑ t ∈ Finset.range N, C (κ + ρ + n + 1 + t) x * y ^ t =
        ∑ t ∈ Finset.range N, C (κ + ρ + n + 1 + t) x * y ^ (κ + ρ + n + 1 + t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [pow_add y _ t]; ring
    rw [← e3, e4, add_comm]
  rw [e1] at e2 ⊢
  generalize ∑ a ∈ Finset.range (N + 1), q (ρ + a) x * y ^ a = Q at h4 e2 ⊢
  generalize ∑ t ∈ Finset.range N, C (κ + ρ + n + 1 + t) x * y ^ t = R at e2 ⊢
  rw [e2, show (y ^ κ * (y ^ ρ * Q) * ∑ l ∈ Finset.range (n + 1), y ^ l * A l x +
      y ^ (κ + ρ + n + 1) * R) / (y ^ ρ * Q) / y ^ κ =
        ∑ l ∈ Finset.range n, y ^ l * A l x + y ^ n * (A n x + y * (R / Q)) by
    rw [Finset.sum_range_succ]
    field_simp
    ring]
  exact (expRem_eq hw (fun l => A l x) n _).symm

/-! ### Integer polynomials -/

open QED.Algebra.RowCert Polynomial

/-- The coefficient of the order `t` in the second variable, as a function of `x`. -/
noncomputable def coefAt (p : Pol2) (t : ℕ) (x : ℝ) : ℝ :=
  (p.coeff t).eval₂ (Int.castRingHom ℝ) x

theorem ev_eq_sum (p : Pol2) (x y : ℝ) {N : ℕ} (hN : p.natDegree < N) :
    ev x y p = ∑ t ∈ Finset.range N, coefAt p t x * y ^ t := by
  rw [ev, coe_eval₂RingHom, eval₂_eq_sum_range' _ hN]
  rfl

theorem continuous_coefAt (p : Pol2) (t : ℕ) : Continuous (coefAt p t) :=
  (p.coeff t).continuous_eval₂ (Int.castRingHom ℝ)

/-- **The expansion of a quotient of integer polynomials.** The coefficients of the expansion are
`a l / e`, with polynomials in `x`. The hypotheses are identities between polynomials, and
`e` and the lowest coefficient of the denominator must not vanish at `x₀`. -/
theorem tendsto_expRem_pol {p q : Pol2} {a : ℕ → ℤ[X]} {e : ℤ[X]} {ρ κ n : ℕ} {x₀ : ℝ}
    (hρ : ∀ i < ρ, q.coeff i = 0) (h0 : coefAt q ρ x₀ ≠ 0)
    (he : e.eval₂ (Int.castRingHom ℝ) x₀ ≠ 0)
    (h : ∀ t ≤ κ + ρ + n, e * p.coeff t =
      ∑ l ∈ Finset.range (n + 1), if κ + l ≤ t then q.coeff (t - (κ + l)) * a l else 0) :
    Tendsto (fun w : ℝ × ℝ => expRem (w.1 - 4) (fun l => (a l).eval₂ (Int.castRingHom ℝ) w.2 /
        e.eval₂ (Int.castRingHom ℝ) w.2)
        (ev w.2 (w.1 - 4) p / ev w.2 (w.1 - 4) q / (w.1 - 4) ^ κ) n)
      (toFour ×ˢ 𝓝 x₀)
      (𝓝 ((a n).eval₂ (Int.castRingHom ℝ) x₀ / e.eval₂ (Int.castRingHom ℝ) x₀)) := by
  set N := p.natDegree + q.natDegree + 1 with hN
  have h1 := tendsto_expRem_quot (p := coefAt p) (q := coefAt q) (N := N) (ρ := ρ) (κ := κ) (n := n)
    (A := fun l x => (a l).eval₂ (Int.castRingHom ℝ) x / e.eval₂ (Int.castRingHom ℝ) x) (x₀ := x₀)
    (fun t => (continuous_coefAt p t).continuousAt) (fun t => (continuous_coefAt q t).continuousAt)
    (fun l _ => ((a l).continuous_eval₂ _).continuousAt.div (e.continuous_eval₂ _).continuousAt he)
    (fun t ht x => by simp [coefAt, coeff_eq_zero_of_natDegree_lt (show p.natDegree < t by omega)])
    (fun t ht x => by simp [coefAt, coeff_eq_zero_of_natDegree_lt (show q.natDegree < t by omega)])
    (fun i hi x => by simp [coefAt, hρ i hi]) h0 fun t ht => ?_
  · refine h1.congr fun w => ?_
    rw [ev_eq_sum p _ _ (show p.natDegree < N by omega),
      ev_eq_sum q _ _ (show q.natDegree < N by omega)]
  · filter_upwards [(e.continuous_eval₂ (Int.castRingHom ℝ)).continuousAt.eventually_ne he]
      with x hx
    have h2 := congrArg (eval₂ (Int.castRingHom ℝ) x) (h t ht)
    rw [eval₂_mul, eval₂_finsetSum] at h2
    rw [← mul_right_inj' hx, Finset.mul_sum]
    refine h2.trans (Finset.sum_congr rfl fun l _ => ?_)
    split_ifs
    · rw [eval₂_mul, coefAt]
      field_simp
    · simp

end QED.FourLoop.Passage
