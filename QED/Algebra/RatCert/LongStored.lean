/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.LongProduct
public import QED.Algebra.RatCert.StoredFastSound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# The limit of a product, with the known part as a stored label

A lane of a group has the column `κ` of a matrix `V`, divided by the denominator of the lane. The
row of the product with this column is known up to powers of `e`: it is the coefficient of `κ` in
a stored label, whose denominators do not contain `e`. `storedProduct_tendsto` gives the limit of
the sum at `e = 0`.
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

noncomputable section

open Filter Topology
open QED.Algebra.RowCert (Pol2 ev py)

/-- The packed label of the column in the lane `t` of the group `g`. -/
def laneColumn (T : ℕ → ℕ) (g t : ℕ) : ℕ := columnAndPowers (T g) t % 2 ^ 64

/-- The denominator of the lane `t` of the group `g`. -/
def laneDenominator (Fs : ℕ → Factor) (T : ℕ → ℕ) (x y : ℂ) (g t : ℕ) : ℂ :=
  denominator Fs x y (functionInteger (T g) t) (columnAndPowers (T g) t / 2 ^ 64)

/-- The entry of a label in the lane `t` of the group `g`: its polynomial divided by the denominator
of the lane. -/
def laneEntry (Fs : ℕ → Factor) (P : ℕ → PackParams) (T : ℕ → ℕ) (x y : ℂ) (L : Label) (g t : ℕ) :
    ℂ := ev x y (labelPoly (P g) L g t) / laneDenominator Fs T x y g t

/-- The coefficient of the column `κ` in a stored value. -/
def StoredValue.coefficient (Fs : ℕ → Factor) (V : StoredValue) (κ : ℕ) (x y : ℂ) : ℂ :=
  V.val Fs (fun k => if k = κ then 1 else 0) x y

/-- A stored value is the sum over different columns `κ` that contain its columns. -/
theorem StoredValue.val_eq_sum_coefficient {n : ℕ} {Fs : ℕ → Factor} {V : StoredValue}
    {κ : Fin n → ℕ} (hκ : Function.Injective κ)
    (h : ∀ a < V.n, ∃ j, κ j = columnAndPowers V.x a % 2 ^ 64) (J : ℕ → ℂ) (x y : ℂ) :
    V.val Fs J x y = ∑ j, V.coefficient Fs (κ j) x y * J (κ j) := by
  simp only [StoredValue.coefficient, StoredValue.val, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨j, hj⟩ := h a (Finset.mem_range.1 ha)
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ h1 => ?_]
  · rw [ite_eq_left hj.symm, mul_one, hj]
  · rw [ite_eq_right fun h2 => h1 (hκ (h2.symm.trans hj.symm)), mul_zero, zero_mul]

/-- If each column stands in one lane only, the entry of an accepted stored label in the lane is the
coefficient of its column in the stored value. -/
theorem laneEntry_eq_coefficient {Fs : ℕ → Factor} {P : ℕ → PackParams} {G : ℕ} {T : ℕ → ℕ}
    {M : StoredLabel} (hP : ∀ g < G, checkParams (P g) = true) (hi : labelSorted M.L = true)
    (hA : checkStoredShape G T M = true) (h : ∀ g < G, checkStoredInGroup Fs P g M = true)
    {g t : ℕ} (hg : g < G) (ht : t < (P g).ts)
    (hT : ∀ g' < G, ∀ t' < (P g').ts, laneColumn T g' t' = laneColumn T g t → g' = g ∧ t' = t)
    (x y : ℂ) (hF : ∀ i < 64, ev x y (Fs i).pol ≠ 0) :
    laneEntry Fs P T x y M.L g t = M.V.coefficient Fs (laneColumn T g t) x y := by
  rw [StoredValue.coefficient, ← storedLabel_sound hP hi hA h _ x y hF, tableValue,
    Finset.sum_eq_single_of_mem g (Finset.mem_range.2 hg) fun g' h1 h2 =>
      Finset.sum_eq_zero fun t' h3 => ?_,
    Finset.sum_eq_single_of_mem t (Finset.mem_range.2 ht) fun t' h1 h2 => ?_]
  · simp [laneEntry, laneValue, laneDenominator, laneColumn, div_eq_mul_inv]
  · have h4 : ¬ laneColumn T g t' = laneColumn T g t := fun h5 =>
      h2 (hT g hg t' (Finset.mem_range.1 h1) h5).2
    exact (congrArg (_ * ·) ((congrArg (· / _) (ite_eq_right h4)).trans (zero_div _))).trans
      (mul_zero _)
  · have h4 : ¬ laneColumn T g' t' = laneColumn T g t := fun h5 =>
      h2 (hT g' (Finset.mem_range.1 h1) t' (Finset.mem_range.1 h3) h5).1
    exact (congrArg (_ * ·) ((congrArg (· / _) (ite_eq_right h4)).trans (zero_div _))).trans
      (mul_zero _)

/-- A denominator without the factor `e` is continuous at `e = 0`, and a quotient by it too. -/
theorem tendsto_div_denominator {Fs : ℕ → Factor} {i₀ : ℕ} (h0 : i₀ < 64) (hF : (Fs i₀).pol = py)
    {x : ℂ} (hx : ∀ i < 64, i ≠ i₀ → ev x 0 (Fs i).pol ≠ 0) (p : Pol2) {k E : ℕ}
    (hE : factorPower E i₀ = 0) :
    Tendsto (fun y => ev x y p / denominator Fs x y k E) (𝓝 0)
      (𝓝 (ev x 0 p / denominator Fs x 0 k E)) := by
  by_cases hk : k = 0
  · simp [denominator, hk]
  have h1 (y : ℂ) : denominator Fs x y k E =
      k * ∏ i ∈ (Finset.range 64).erase i₀, ev x y (Fs i).pol ^ factorPower E i := by
    rw [denominator_split h0 hF, hE, pow_zero, one_mul]
  simp only [h1]
  refine ((ev_continuous x p).tendsto 0).div (tendsto_denominatorAtZero Fs i₀ x k E)
    (mul_ne_zero (by exact_mod_cast hk) (Finset.prod_ne_zero_iff.2 fun i hi => ?_))
  obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hi
  exact pow_ne_zero _ (hx i (Finset.mem_range.1 h3) h2)

/-- Two factors that are not zero are cancelled; the other denominators may be zero. -/
private theorem cancel_powers {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c M w K Q : ℂ) :
    c / K * (M / (b * Q)) + w / (K * Q) = (a * c * M + a * b * w) / (a * K) / (b * Q) := by
  rw [div_div, show a * c * M + a * b * w = a * (c * M + b * w) by ring,
    show a * K * (b * Q) = a * (b * (K * Q)) by ring, mul_div_mul_left _ _ ha, add_div,
    mul_div_mul_left _ _ hb, div_mul_div_comm, show K * (b * Q) = b * (K * Q) by ring]

/-- **The limit of an entry of a product.** The entry `j` of the column is the lane `t` of the group
`g` in the label `L j`. More powers of `e` are compared than the denominators of the row and of the
lane contain together (`hs`), the factor `v` of the known part has all powers of `e` of the row
(`hv`), and the stored known part has no `e` in its denominators (`hM`). -/
theorem storedProduct_tendsto {n : ℕ} {Fs : ℕ → Factor} {P : ℕ → PackParams} {c : DigitClass}
    {G q : ℕ} {T : ℕ → ℕ} {r : LongRelation} {M : StoredLabel} {L : Fin n → Label}
    (hL : Function.Injective fun j => (L j).key) (h : ∀ u ∈ r.list, ∃ j, L j = u.2.2)
    (hP : ∀ g < G, checkParams (P g) = true) (hrM : r.M = M.L) (hi : labelSorted M.L = true)
    (hA : checkStoredShape G T M = true) (hG : ∀ g < G, checkStoredInGroup Fs P g M = true)
    {g t : ℕ} (hg : g < G) (ht : t < (P g).ts)
    (hT : ∀ g' < G, ∀ t' < (P g').ts, laneColumn T g' t' = laneColumn T g t → g' = g ∧ t' = t)
    (hr : checkLongShape r = true) (hR : checkLongInGroup Fs (P g) c q g r = true)
    (hS : ∀ j, smallLabelInGroup (P g) g (L j) = true)
    (hMs : smallLabelInGroup (P g) g M.L = true)
    {i₀ : ℕ} (h0 : i₀ < 64) (hF : (Fs i₀).pol = py)
    (hs : factorPower r.E i₀ + factorPower (columnAndPowers (T g) t / 2 ^ 64) i₀ <
      comparedPowers q t)
    (hv : factorPower (cofactorPowers r.v) i₀ = factorPower r.E i₀)
    (hM : ∀ p < M.V.n, factorPower (columnAndPowers M.V.x p / 2 ^ 64) i₀ = 0)
    {x : ℂ} (hx : ∀ i < 64, i ≠ i₀ → ev x 0 (Fs i).pol ≠ 0)
    {α : Type*} {l : Filter α} {y : α → ℂ} (hy : Tendsto y l (𝓝 0)) (hy0 : ∀ᶠ d in l, y d ≠ 0)
    (hFs : ∀ᶠ d in l, ∀ i < 64, ev x (y d) (Fs i).pol ≠ 0) :
    Tendsto (fun d => ∑ j, r.entry Fs x (y d) (L j).key * laneEntry Fs P T x (y d) (L j) g t) l
      (𝓝 (denominatorAtZero Fs i₀ x (cofactorInteger r.v) (cofactorPowers r.v) /
        denominatorAtZero Fs i₀ x r.K r.E * M.V.coefficient Fs (laneColumn T g t) x 0)) := by
  obtain ⟨R, -, hRv⟩ := longLaneSound Fs (P g) c q g r (hP g hg) hr hR
    (fun u hu => by obtain ⟨j, hj⟩ := h u hu; exact hj ▸ hS j) (hrM ▸ hMs) t ht
  have hK : r.K ≠ 0 := by
    obtain ⟨⟨N, B, z⟩, K, E, v, M', p, n⟩ := r
    simp only [checkLongShape, lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hr
    have := hr.2.1.1
    change K ≠ 0
    omega
  have hpr (E : ℕ) : ∏ i ∈ (Finset.range 64).erase i₀, ev x 0 (Fs i).pol ^ factorPower E i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
      exact pow_ne_zero _ (hx i (Finset.mem_range.1 h2) h1)
  have hD : denominatorAtZero Fs i₀ x r.K r.E ≠ 0 := mul_ne_zero (by exact_mod_cast hK) (hpr _)
  -- the known part
  have h1 : Tendsto (fun d => M.V.coefficient Fs (laneColumn T g t) x (y d)) l
      (𝓝 (M.V.coefficient Fs (laneColumn T g t) x 0)) := by
    refine Tendsto.comp (g := fun y => M.V.coefficient Fs (laneColumn T g t) x y) ?_ hy
    exact tendsto_finsetSum _ fun p hp =>
      (tendsto_div_denominator h0 hF hx _ (hM p (Finset.mem_range.1 hp))).mul_const _
  have h2 (k E : ℕ) := (tendsto_denominatorAtZero Fs i₀ x k E).comp hy
  -- the powers of `e` that are left
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hs
  set A := columnAndPowers (T g) t / 2 ^ 64 with hAd
  set k := functionInteger (T g) t with hk
  have h3 : Tendsto (fun d => y d ^ (m + 1) * ev x (y d) R /
      ((r.K * ∏ i ∈ (Finset.range 64).erase i₀, ev x (y d) (Fs i).pol ^ factorPower r.E i) *
        (k * ∏ i ∈ (Finset.range 64).erase i₀, ev x (y d) (Fs i).pol ^ factorPower A i))) l
      (𝓝 0) := by
    by_cases hk0 : k = 0
    · simp only [hk0, Nat.cast_zero, zero_mul, mul_zero, div_zero]
      exact tendsto_const_nhds
    have h4 := ((hy.pow (m + 1)).mul (((ev_continuous x R).tendsto 0).comp hy)).div
      ((h2 r.K r.E).mul (h2 k A)) (mul_ne_zero hD (mul_ne_zero (by exact_mod_cast hk0) (hpr A)))
    rw [zero_pow (Nat.succ_ne_zero m), zero_mul, zero_div] at h4
    exact h4
  have h5 := (((h2 (cofactorInteger r.v) (cofactorPowers r.v)).div (h2 r.K r.E) hD).mul h1).add h3
  rw [add_zero] at h5
  refine h5.congr' ?_
  filter_upwards [hy0, hFs] with d hd hFd
  have h6 : ∑ j, r.entry Fs x (y d) (L j).key * laneEntry Fs P T x (y d) (L j) g t =
      r.val Fs x (y d) (fun L => ev x (y d) (labelPoly (P g) L g t)) /
        laneDenominator Fs T x (y d) g t := by
    rw [r.val_eq_sum Fs x (y d) hL h, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  rw [h6, hRv x (y d) hFd, hrM, ← laneEntry_eq_coefficient hP hi hA hG hg ht hT x (y d) hFd,
    laneEntry, laneDenominator, ← hAd, ← hk, denominator_split h0 hF, denominator_split h0 hF,
    denominator_split h0 hF, hv, hm]
  have h7 : y d ^ factorPower r.E i₀ ≠ 0 := pow_ne_zero _ hd
  have h8 : y d ^ factorPower A i₀ ≠ 0 := pow_ne_zero _ hd
  have h9 : y d ^ (factorPower r.E i₀ + factorPower A i₀ + m + 1) =
      y d ^ factorPower r.E i₀ * y d ^ factorPower A i₀ * y d ^ (m + 1) := by ring
  rw [h9, mul_assoc (y d ^ factorPower r.E i₀ * y d ^ factorPower A i₀)]
  simp only [Pi.div_apply, Function.comp_apply]
  exact cancel_powers h7 h8 _ _ _ _ _

end

end QED.Algebra.RatCert.Replay

end
