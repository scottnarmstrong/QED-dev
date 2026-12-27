/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.WardChain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Fin

/-!
# The irreducible graphs with one longitudinal photon, order by order

`Orders` contains, for one side of the external photon, the irreducible self-energies `σ n`, `σ' n`
with `n` other photons, at the external momentum and at the moved one. The chains of words then
give the propagator with all chains (`Orders.dressed`), so the identities of `WardChain` hold for
the power series, and hence for every number of other photons.

* `rows_zero`, `rows_one`, `rows_two`: the sum over the irreducible vertex graphs with zero, one and
  two other photons, written out over chains of words;
* `rows_shell`: between spinors on the shell this sum, together with the insertions `-Γ n + t` of
  the shares, is the insertion at momentum zero plus `t`. Here `t` is the graph that consists of a
  single counterterm vertex, for the case that it is not among the graphs of the sum;
* `selfAt_zero`, `selfAt_one`, `selfAt_shares`: the same for the self-energy, with no and with one
  other photon, and the result with the shares;
* `family_pair`, `family_leave`, `family_enter`: sums over a family of words give the terms of
  `rows_zero`, `rows_one`, `rows_two`;
* `line_share`: the insertion of the share of the self-energy into a line is a multiple of the line.
-/

@[expose] public section

namespace QED.FourLoop.SetThree.Ward

open PowerSeries

variable {R : Type*} [Ring R]

/-! ### Power series -/

/-- The irreducible self-energies by the number of the other photons. -/
structure Orders (R : Type*) where
  a : R
  s : R
  σ : ℕ → R
  σ' : ℕ → R

namespace Orders

/-- The sums over all orders. -/
noncomputable def side (T : Orders R) : Side R⟦X⟧ where
  a := C T.a
  s := C T.s
  σ := PowerSeries.mk T.σ
  σ' := PowerSeries.mk T.σ'
  g := PowerSeries.mk (chain T.s T.σ')

theorem coeff_full_zero (T : Orders R) (h : T.σ 0 = 0) : coeff 0 T.side.full = T.a := by
  simp [side, Side.full, h]

theorem first (T : Orders R) (h : T.σ' 0 = 0) :
    T.side.g = T.side.s + T.side.s * T.side.σ' * T.side.g := by
  ext n
  cases n with
  | zero => simp [side, chain_zero, h]
  | succ n =>
    rw [mul_assoc, map_add]
    simp only [side, coeff_mk, coeff_C_mul, coeff_C, Nat.succ_ne_zero, ite_false, zero_add]
    rw [chain, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_range_reflect, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    simp only [coeff_mk]
    have e : T.σ' (n + 1 + 1 - 1 - (n + 1)) = 0 := by simpa using h
    rw [e, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    congr 2; omega

/-- A power series that reproduces itself after multiplication by a series without constant term is
zero. -/
theorem eq_zero_of_mul {f x : R⟦X⟧} (hf : coeff 0 f = 0) (h : x = f * x) : x = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have e := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · rw [h0, hf, zero_mul]
    · rw [ih p.2 (by omega), map_zero, mul_zero]

/-- **The chains of words give the propagator with all chains.** -/
theorem dressed (T : Orders R) (h : T.σ' 0 = 0) : T.side.Dressed := by
  refine ⟨T.first h, ?_⟩
  have h1 := T.first h
  have h0 : coeff 0 (T.side.s * T.side.σ') = 0 := by simp [side, coeff_mul, h]
  have h2 : T.side.g - T.side.s - T.side.g * T.side.σ' * T.side.s =
      T.side.s * T.side.σ' * (T.side.g - T.side.s - T.side.g * T.side.σ' * T.side.s) := by
    generalize T.side.g = g at *
    generalize T.side.s = s at *
    generalize T.side.σ' = x at *
    have e : g - s = s * x * g := by rw [sub_eq_iff_eq_add']; exact h1
    have e' : g * x * s = s * x * s + s * x * g * x * s := by
      conv_lhs => rw [h1]
      noncomm_ring
    conv_lhs => rw [e, e']
    noncomm_ring
  have h3 := eq_zero_of_mul h0 h2
  rwa [sub_sub, sub_eq_zero] at h3

end Orders

/-! ### The sums over graphs -/

/-- The irreducible vertex graphs with one longitudinal and `n` other photons. -/
noncomputable def rows (l r : Orders R) (Γ Γ' δ : ℕ → R) (n : ℕ) : R :=
  coeff n (vertexRows l.side r.side (PowerSeries.mk Γ) (PowerSeries.mk Γ') (PowerSeries.mk δ))

/-- Both ends on the only word of the graph, or on the external lines. -/
def onWord (l r : Orders R) (Γ Γ' δ : R) : R :=
  l.a * l.s * Γ' * (r.s * r.a) - l.a * l.s * Γ - Γ * (r.s * r.a) + Γ + δ

/-- One end on the last word `x` or on the external line on its left; `y` is the moved word. -/
def onLast (l : Orders R) (x y : R) : R := x - l.a * l.s * y

/-- One end on the first word or on the external line on its right. -/
def onFirst (r : Orders R) (x y : R) : R := x - y * (r.s * r.a)

theorem rows_expand (l r : Orders R) (Γ Γ' δ : ℕ → R) (n : ℕ) :
    rows l r Γ Γ' δ n = onWord l r (Γ n) (Γ' n) (δ n) +
      ∑ p ∈ Finset.antidiagonal n, (∑ q ∈ Finset.antidiagonal p.1,
        onLast l (Γ q.1) (Γ' q.1) * chain r.s r.σ' q.2) * onFirst r (r.σ p.2) (r.σ' p.2) +
      ∑ p ∈ Finset.antidiagonal n, (∑ q ∈ Finset.antidiagonal p.1,
        onLast l (l.σ q.1) (l.σ' q.1) * chain l.s l.σ' q.2) * onFirst r (Γ p.2) (Γ' p.2) +
      ∑ p ∈ Finset.antidiagonal n, (∑ q ∈ Finset.antidiagonal p.1,
        (∑ t ∈ Finset.antidiagonal q.1, (∑ v ∈ Finset.antidiagonal t.1,
          onLast l (l.σ v.1) (l.σ' v.1) * chain l.s l.σ' v.2) * Γ' t.2) * chain r.s r.σ' q.2) *
          onFirst r (r.σ p.2) (r.σ' p.2) := by
  have c1 (x : R) (f g : ℕ → R) : (PowerSeries.mk f : R⟦X⟧) - C x * PowerSeries.mk g =
      PowerSeries.mk fun i => f i - x * g i := by
    ext i; simp
  have c2 (x : R) (f g : ℕ → R) : (PowerSeries.mk f : R⟦X⟧) - PowerSeries.mk g * C x =
      PowerSeries.mk fun i => f i - g i * x := by
    ext i; simp
  simp only [rows, vertexRows, Side.leave, Side.enter, Orders.side, ← map_mul C, c1, c2, map_add,
    map_sub, coeff_mul_C, coeff_C_mul, coeff_mk]
  simp only [coeff_mul, coeff_mk, onWord, onLast, onFirst]

/-- No other photon: one graph with four places. -/
theorem rows_zero (l r : Orders R) (Γ Γ' δ : ℕ → R) (hl : l.σ 0 = 0) (hl' : l.σ' 0 = 0)
    (hr : r.σ 0 = 0) (hr' : r.σ' 0 = 0) :
    rows l r Γ Γ' δ 0 = onWord l r (Γ 0) (Γ' 0) (δ 0) := by
  simp [rows_expand, onLast, onFirst, hl, hl', hr, hr']

/-- One other photon: one word, or two words. -/
theorem rows_one (l r : Orders R) (Γ Γ' δ : ℕ → R) (hl : l.σ 0 = 0) (hl' : l.σ' 0 = 0)
    (hr : r.σ 0 = 0) (hr' : r.σ' 0 = 0) :
    rows l r Γ Γ' δ 1 = onWord l r (Γ 1) (Γ' 1) (δ 1) +
      onLast l (Γ 0) (Γ' 0) * r.s * onFirst r (r.σ 1) (r.σ' 1) +
      onLast l (l.σ 1) (l.σ' 1) * l.s * onFirst r (Γ 0) (Γ' 0) := by
  have z1 : onLast l (l.σ 0) (l.σ' 0) = 0 := by simp [onLast, hl, hl']
  have z2 : onFirst r (r.σ 0) (r.σ' 0) = 0 := by simp [onFirst, hr, hr']
  simp [rows_expand, Finset.Nat.antidiagonal_succ, z1, z2, chain_zero]

/-- Two other photons: one, two or three words. -/
theorem rows_two (l r : Orders R) (Γ Γ' δ : ℕ → R) (hl : l.σ 0 = 0) (hl' : l.σ' 0 = 0)
    (hr : r.σ 0 = 0) (hr' : r.σ' 0 = 0) :
    rows l r Γ Γ' δ 2 = onWord l r (Γ 2) (Γ' 2) (δ 2) +
      (onLast l (Γ 0) (Γ' 0) * r.s * onFirst r (r.σ 2) (r.σ' 2) +
        onLast l (Γ 0) (Γ' 0) * (r.s * r.σ' 1 * r.s) * onFirst r (r.σ 1) (r.σ' 1) +
        onLast l (Γ 1) (Γ' 1) * r.s * onFirst r (r.σ 1) (r.σ' 1)) +
      (onLast l (l.σ 2) (l.σ' 2) * l.s * onFirst r (Γ 0) (Γ' 0) +
        onLast l (l.σ 1) (l.σ' 1) * (l.s * l.σ' 1 * l.s) * onFirst r (Γ 0) (Γ' 0) +
        onLast l (l.σ 1) (l.σ' 1) * l.s * onFirst r (Γ 1) (Γ' 1)) +
      onLast l (l.σ 1) (l.σ' 1) * l.s * Γ' 0 * r.s * onFirst r (r.σ 1) (r.σ' 1) := by
  have z1 : onLast l (l.σ 0) (l.σ' 0) = 0 := by simp [onLast, hl, hl']
  have z2 : onFirst r (r.σ 0) (r.σ' 0) = 0 := by simp [onFirst, hr, hr']
  simp [rows_expand, Finset.Nat.antidiagonal_succ, z1, z2, chain_zero, chain_one, add_mul]
  abel

/-- **The longitudinal photon between spinors on the shell**, with `n` other photons and for any
momentum transfer. The shares insert `-Γ n + t`: `t` is the graph with a single counterterm vertex,
if it is not among the graphs of the sum. The hypotheses are the mass conditions: the inverse
propagator and the irreducible self-energies annihilate the spinors. -/
theorem rows_shell (l r : Orders R) (Γ Γ' δ : ℕ → R) (hl : l.σ' 0 = 0) (hr : r.σ' 0 = 0)
    {w u : R} {n : ℕ} (hw : w * l.a = 0) (hwσ : ∀ i ≤ n, w * l.σ i = 0) (hu : r.a * u = 0)
    (huσ : ∀ i ≤ n, r.σ i * u = 0) (t : R) :
    w * (rows l r Γ Γ' δ n + (-Γ n + t)) * u = w * (δ n + t) * u := by
  have hL : ∀ i ≤ n, w * coeff i l.side.full = 0 := fun i hi => by
    simp only [Orders.side, Side.full, map_sub, coeff_mk, coeff_C, mul_sub, hwσ i hi, sub_zero]
    split_ifs <;> simp [hw]
  have hR : ∀ i ≤ n, coeff i r.side.full * u = 0 := fun i hi => by
    simp only [Orders.side, Side.full, map_sub, coeff_mk, coeff_C, sub_mul, huσ i hi, sub_zero]
    split_ifs <;> simp [hu]
  have left (x : R⟦X⟧) : w * coeff n (l.side.full * x) = 0 := by
    rw [coeff_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [← mul_assoc, hL p.1 (by have := Finset.mem_antidiagonal.mp hp; omega), zero_mul]
  have right (x : R⟦X⟧) : coeff n (x * r.side.full) * u = 0 := by
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mul_assoc, hR p.2 (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero]
  have e : rows l r Γ Γ' δ n + (-Γ n + t) =
      coeff n (l.side.full * (l.side.g * PowerSeries.mk Γ' * r.side.g * r.side.full)) -
        coeff n (l.side.full * (l.side.g * PowerSeries.mk Γ)) -
        coeff n (PowerSeries.mk Γ * r.side.g * r.side.full) +
        (δ n + t) := by
    rw [rows, vertexRows_eq _ _ (l.dressed hl) (r.dressed hr)]
    simp only [map_add, map_sub, coeff_mk, mul_assoc]
    abel
  rw [e, mul_add, mul_sub, mul_sub, left, left, zero_sub, neg_zero, zero_sub, add_mul, neg_mul,
    mul_assoc w (coeff n _) u, right, mul_zero, neg_zero, zero_add]

/-! ### The self-energy -/

/-- The irreducible self-energy graphs with one longitudinal and `n` other photons; `K` is the
contracted vertex. -/
noncomputable def selfAt (T : Orders R) (K : R) (δ : ℕ → R) (n : ℕ) : R :=
  coeff n (selfRows T.side (C K) (PowerSeries.mk δ))

theorem selfAt_expand (T : Orders R) (K : R) (δ : ℕ → R) (n : ℕ) :
    selfAt T K δ n = (if n = 0 then K * T.s * K else 0) +
      onWord T T (T.σ n) (T.σ' n) (δ n) +
      ∑ p ∈ Finset.antidiagonal n, (∑ q ∈ Finset.antidiagonal p.1,
        onLast T (T.σ q.1) (T.σ' q.1) * chain T.s T.σ' q.2) * onFirst T (T.σ p.2) (T.σ' p.2) := by
  have c1 (x : R) (f g : ℕ → R) : (PowerSeries.mk f : R⟦X⟧) - C x * PowerSeries.mk g =
      PowerSeries.mk fun i => f i - x * g i := by
    ext i; simp
  have c2 (x : R) (f g : ℕ → R) : (PowerSeries.mk f : R⟦X⟧) - PowerSeries.mk g * C x =
      PowerSeries.mk fun i => f i - g i * x := by
    ext i; simp
  simp only [selfAt, selfRows, Side.leave, Side.enter, Orders.side, ← map_mul C, c1, c2, map_add,
    map_sub, coeff_mul_C, coeff_C_mul, coeff_mk, coeff_C]
  simp only [coeff_mul, coeff_mk, onWord, onLast, onFirst]

/-- No other photon: the graph with one line. -/
theorem selfAt_zero (T : Orders R) (K : R) (δ : ℕ → R) (h : T.σ 0 = 0) (h' : T.σ' 0 = 0)
    (hδ : δ 0 = 0) : selfAt T K δ 0 = K * T.s * K := by
  simp [selfAt_expand, onWord, onLast, onFirst, h, h', hδ]

/-- One other photon: one word. -/
theorem selfAt_one (T : Orders R) (K : R) (δ : ℕ → R) (h : T.σ 0 = 0) (h' : T.σ' 0 = 0) :
    selfAt T K δ 1 = onWord T T (T.σ 1) (T.σ' 1) (δ 1) := by
  have z1 : onLast T (T.σ 0) (T.σ' 0) = 0 := by simp [onLast, h, h']
  have z2 : onFirst T (T.σ 0) (T.σ' 0) = 0 := by simp [onFirst, h, h']
  simp [selfAt_expand, Finset.Nat.antidiagonal_succ, z1, z2]

/-- **The self-energy with its shares**: the product of three series, with the inverse full
propagator on both sides, beside the insertions at momentum zero. -/
theorem selfAt_shares (T : Orders R) (h' : T.σ' 0 = 0) {b K : R} (hs : Inverse T.s b)
    (hK : K = b - T.a) (δ : ℕ → R) (n : ℕ) :
    selfAt T K δ n - (T.σ n - if n = 0 then T.a else 0) =
      coeff n (T.side.full * T.side.g * T.side.full) + ((if n = 0 then K else 0) + δ n) := by
  have hs' : Inverse T.side.s (C b) := by
    constructor
    · change C T.s * C b = 1
      rw [← map_mul, hs.1, map_one]
    · change C b * C T.s = 1
      rw [← map_mul, hs.2, map_one]
  have hK' : C K = C b - T.side.a := by rw [hK, map_sub]; rfl
  rw [selfAt, selfRows_eq T.side (T.dressed h') _ hs' hK']
  simp only [map_add, map_sub, coeff_mk, coeff_C]
  have e : coeff n T.side.full = (if n = 0 then T.a else 0) - T.σ n := by
    simp only [Side.full, Orders.side, map_sub, coeff_mk, coeff_C]
  rw [e]
  abel

/-! ### Families of words -/

section Family
variable {𝕜 ι : Type*} [CommRing 𝕜] [Algebra 𝕜 R] (I : Finset ι) (c : ι → 𝕜)
  (W : ι → List (Letter R))

/-- Both ends on a word of the family or on its external lines. -/
theorem family_pair (l r : Orders R) {b K b' K' : R} (ht : Inverse l.s b) (hK : K = b - l.a)
    (ht' : Inverse r.s b') (hK' : K' = b' - r.a) (h : ∀ i ∈ I, ∀ x ∈ W i, x.HasWard) :
    ∑ i ∈ I, c i • pairSum (Letter.left l.a l.s K :: (W i ++ [Letter.right r.a r.s K'])) =
      onWord l r (∑ i ∈ I, c i • value (W i)) (∑ i ∈ I, c i • moved (W i))
        (∑ i ∈ I, c i • restSum (W i)) := by
  rw [Finset.sum_congr rfl fun i hi => congrArg (c i • ·) (pairSum_legs (h i hi) ht hK ht' hK')]
  simp only [onWord, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- One end on a word of the family or on the external line on its left. -/
theorem family_leave (l : Orders R) {b K : R} (ht : Inverse l.s b) (hK : K = b - l.a)
    (h : ∀ i ∈ I, ∀ x ∈ W i, x.HasWard) :
    ∑ i ∈ I, c i • leaveSum (Letter.left l.a l.s K :: W i) =
      onLast l (∑ i ∈ I, c i • value (W i)) (∑ i ∈ I, c i • moved (W i)) := by
  have e : ∀ i ∈ I, c i • leaveSum (Letter.left l.a l.s K :: W i) =
      c i • value (W i) - l.a * l.s * (c i • moved (W i)) := fun i hi => by
    rw [leaveSum_eq (List.forall_mem_cons.mpr ⟨Letter.ward_left ht hK, h i hi⟩), value_cons,
      moved_cons]
    simp [Letter.left, smul_sub]
  rw [Finset.sum_congr rfl e, onLast, Finset.sum_sub_distrib, Finset.mul_sum]

/-- One end on a word of the family or on the external line on its right. -/
theorem family_enter (r : Orders R) {b K : R} (ht : Inverse r.s b) (hK : K = b - r.a)
    (h : ∀ i ∈ I, ∀ x ∈ W i, x.HasWard) :
    ∑ i ∈ I, c i • enterSum (W i ++ [Letter.right r.a r.s K]) =
      onFirst r (∑ i ∈ I, c i • value (W i)) (∑ i ∈ I, c i • moved (W i)) := by
  have e : ∀ i ∈ I, c i • enterSum (W i ++ [Letter.right r.a r.s K]) =
      c i • value (W i) - c i • moved (W i) * (r.s * r.a) := fun i hi => by
    have hw : ∀ x ∈ W i ++ [Letter.right r.a r.s K], x.HasWard := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact h i hi x hx
      · rw [List.mem_singleton.mp hx]; exact Letter.ward_right ht hK
    rw [enterSum_eq hw, value_append, moved_append]
    simp [Letter.right, smul_sub]
  rw [Finset.sum_congr rfl e, onFirst, Finset.sum_sub_distrib, Finset.sum_mul]

end Family

/-! ### The share of a line -/

/-- The share of the self-energy on a line. -/
theorem line_share {𝕜 : Type*} [CommRing 𝕜] [Algebra 𝕜 R] (z : 𝕜) {s a : R} (h : Inverse s a) :
    s * -(z • a) * s = -(z • s) := by
  rw [mul_neg, neg_mul, mul_smul_comm, h.1, smul_mul_assoc, one_mul]

end QED.FourLoop.SetThree.Ward
end
