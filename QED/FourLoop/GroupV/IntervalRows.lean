/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SetCoefficient
public import QED.DimReg.GaussSplitZero
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Momenta of the lines of a word: signs of the exponent on the shell

The momenta of the lines of a word form a matrix with entries `0` and `1` in which the ones of each
column are consecutive. Its minors are `0`, `1` or `-1`. It follows that the exponent of the
Gaussian integral has the sign that is needed for the integral at `p² = -1` with electron mass `1`
(`HasIntervalRows.signs`).
-/

@[expose] public section

open QED.DimReg QED.DimReg.DilVal MeasureTheory
open Matrix

namespace QED.FourLoop.GroupV

noncomputable section

/-- **Lines in the order of a word.** The coefficients of the momenta are `0` or `1`; a line without
the external momentum has the momentum of one loop; and the lines with the external momentum can be
put in an order in which each loop momentum is on consecutive lines. -/
def HasIntervalRows {L N : ℕ} (u : Fin N → Fin (L + 1) → ℝ) : Prop :=
  (∀ i j, u i j = 0 ∨ u i j = 1) ∧
  (∀ i, u i (Fin.last L) = 0 → ∃ a, LineCone.loopPart u i = Pi.single a 1) ∧
  ∃ p : Fin N ↪ ℕ, ∀ i j k, p i ≤ p j → p j ≤ p k →
    u i (Fin.last L) = 1 → u j (Fin.last L) = 1 → u k (Fin.last L) = 1 →
    ∀ a : Fin L, u i a.castSucc = 1 → u k a.castSucc = 1 → u j a.castSucc = 1

/-- The real values represented by `SignType`. -/
private theorem mem_sign_range {x : ℝ} :
    x ∈ Set.range (SignType.cast : SignType → ℝ) ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

/-- The three possible determinant values are closed under multiplication. -/
private theorem mul_mem_sign_range {a b : ℝ}
    (ha : a ∈ Set.range (SignType.cast : SignType → ℝ))
    (hb : b ∈ Set.range (SignType.cast : SignType → ℝ)) :
    a * b ∈ Set.range (SignType.cast : SignType → ℝ) := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  exact ⟨s * t, SignType.coe_mul s t⟩

/-- In a signed column with distinct nonzero values, a nonzero sum forces a single entry. -/
private theorem single_of_nonzero_sum {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.range (SignType.cast : SignType → ℝ))
    (hu : ∀ i k, x i ≠ 0 → x i = x k → i = k)
    (hs : ∑ i, x i ≠ 0) :
    ∃ i, ∀ k, k ≠ i → x k = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  refine ⟨i, fun k hki => ?_⟩
  by_contra hk
  have hne : x i ≠ x k := fun h => hki (hu i k hi h).symm
  have hcancel : x i + x k = 0 := by
    rcases mem_sign_range.mp (hx i) with h | h | h <;>
      rcases mem_sign_range.mp (hx k) with h' | h' | h' <;> simp_all
  have hx' (r : Fin n) :
      x r = (if r = i then x i else 0) + (if r = k then x k else 0) := by
    by_cases hri : r = i
    · simp [hri, hki.symm]
    by_cases hrk : r = k
    · simp [hrk, hki]
    suffices x r = 0 by simp [this, hri, hrk]
    by_contra hr
    have hri' : x i ≠ x r := fun h => hri (hu i r hi h).symm
    have hrk' : x k ≠ x r := fun h => hrk (hu k r hk h).symm
    rcases mem_sign_range.mp (hx i) with h | h | h <;>
      rcases mem_sign_range.mp (hx k) with h' | h' | h' <;>
      rcases mem_sign_range.mp (hx r) with h'' | h'' | h'' <;> simp_all
  apply hs
  calc
    ∑ r, x r = ∑ r, ((if r = i then x i else 0) + (if r = k then x k else 0)) :=
      Finset.sum_congr rfl fun r _ => hx' r
    _ = 0 := by simp [Finset.sum_add_distrib, hcancel]

/-- A square matrix with at most one `1` and one `-1` per column has signed determinant. -/
private theorem det_mem_sign_range_of_sparse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j ∈ Set.range (SignType.cast : SignType → ℝ))
    (hu : ∀ i k j, A i j ≠ 0 → A i j = A k j → i = k) :
    A.det ∈ Set.range (SignType.cast : SignType → ℝ) := by
  classical
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    by_cases hz : ∀ j, ∑ i, A i j = 0
    · have hrow : ∑ i, (1 : ℝ) • A i = 0 := by
        funext j
        change (∑ i, (1 : ℝ) • (fun k => A i k)) j = 0
        rw [Finset.sum_apply]
        simpa only [one_smul] using hz j
      have hd := A.det_updateRow_sum 0 (fun _ => 1)
      rw [hrow, one_smul, Matrix.det_eq_zero_of_row_eq_zero 0 (by simp)] at hd
      exact ⟨0, by simpa using hd⟩
    · obtain ⟨j, hj⟩ := not_forall.mp hz
      obtain ⟨i, hi⟩ := single_of_nonzero_sum (fun i => hA i j) (fun i k => hu i k j) hj
      have hd := A.det_succ_column j
      rw [Finset.sum_eq_single i (fun k _ hki => by simp [hi k hki]) (by simp)] at hd
      rw [hd]
      refine mul_mem_sign_range (mul_mem_sign_range ?_ (hA i j)) ?_
      · exact ⟨(-1 : SignType) ^ (i + j : ℕ), by simp⟩
      · exact ih _ (fun a b => hA _ _) (fun a b c h0 h1 =>
          Fin.succAbove_right_injective (hu _ _ _ h0 h1))

/-- A binary column whose ones form a single interval, possibly empty. -/
private def OneInterval {ι : Type*} [LE ι] (x : ι → ℝ) : Prop :=
  (∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ ⦃i j k⦄, i ≤ j → j ≤ k → x i = 1 → x k = 1 → x j = 1

/-- Prepending a zero preserves the interval of ones. -/
private theorem OneInterval.cons_zero {n : ℕ} {x : Fin n → ℝ} (hx : OneInterval x) :
    OneInterval (Fin.cons 0 x) := by
  refine ⟨fun i => Fin.cases (by simp) (fun j => by simpa using hx.1 j) i, ?_⟩
  intro i j k hij hjk hi hk
  cases i using Fin.cases with
  | zero => simp at hi
  | succ i =>
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      cases k using Fin.cases with
      | zero => simp at hjk
      | succ k =>
        simpa using hx.2 (Fin.succ_le_succ_iff.mp hij) (Fin.succ_le_succ_iff.mp hjk)
          (by simpa using hi) (by simpa using hk)

/-- Taking adjacent differences leaves at most one rise and one fall. -/
private theorem OneInterval.differences {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : OneInterval x) :
    let d := fun i : Fin n => x i.succ - x i.castSucc
    (∀ i, d i ∈ Set.range (SignType.cast : SignType → ℝ)) ∧
      (∀ i k, d i ≠ 0 → d i = d k → i = k) := by
  dsimp only
  let d := fun i : Fin n => x i.succ - x i.castSucc
  have step (i : Fin n) : d i = 0 ∨
      (d i = 1 ∧ x i.succ = 1 ∧ x i.castSucc = 0) ∨
      (d i = -1 ∧ x i.succ = 0 ∧ x i.castSucc = 1) := by
    rcases hx.1 i.succ with h | h <;> rcases hx.1 i.castSucc with h' | h' <;>
      simp [d, h, h']
  refine ⟨fun i => mem_sign_range.mpr ((step i).imp_right (Or.imp And.left And.left)), ?_⟩
  have distinct {i k : Fin n} (hik : i < k) (hi : d i ≠ 0) : d i ≠ d k := by
    intro he
    have hbetween : i.succ ≤ k.castSucc := by
      simpa only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] using Nat.succ_le_of_lt hik
    rcases (step i).resolve_left hi with h | h <;>
      rcases (step k).resolve_left (he ▸ hi) with h' | h'
    · have := hx.2 hbetween k.castSucc_le_succ h.2.1 h'.2.1
      rw [h'.2.2] at this
      norm_num at this
    · norm_num [h.1, h'.1] at he
    · norm_num [h.1, h'.1] at he
    · have := hx.2 i.castSucc_le_succ hbetween h.2.2 h'.2.2
      rw [h.2.1] at this
      norm_num at this
  intro i k hi he
  change d i = d k at he
  exact le_antisymm (le_of_not_gt fun h => distinct h (he ▸ hi) he.symm)
    (le_of_not_gt fun h => distinct h hi he)

/-- For square interval matrices, adjacent row differences preserve the determinant. -/
private theorem det_mem_sign_range_of_interval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ j, OneInterval (fun i => A i j)) :
    A.det ∈ Set.range (SignType.cast : SignType → ℝ) := by
  cases n with
  | zero => exact ⟨1, by simp⟩
  | succ n =>
    let x (j : Fin (n + 1)) : Fin (n + 2) → ℝ := Fin.cons 0 (fun i => A i j)
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j => x j i.succ - x j i.castSucc
    have hd : A.det = B.det := by
      apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
      · intro j
        simp [B, x]
      · intro i j
        simp [B, x, Fin.castSucc_succ]
    rw [hd]
    exact det_mem_sign_range_of_sparse B
      (fun i j => ((hA j).cons_zero.differences).1 i)
      (fun i k j => ((hA j).cons_zero.differences).2 i k)

/-- Every square submatrix can be sorted into a square interval matrix. -/
private theorem isTotallyUnimodular_of_interval {ι κ : Type*} (A : Matrix ι κ ℝ)
    (p : ι → ℕ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hint : ∀ i j k, p i ≤ p j → p j ≤ p k → ∀ a, A i a = 1 → A k a = 1 → A j a = 1) :
    A.IsTotallyUnimodular := by
  intro n f g _ _
  let σ := Tuple.sort (p ∘ f)
  have hs : Monotone (p ∘ f ∘ σ) := Tuple.monotone_sort (p ∘ f)
  let B := (A.submatrix f g).submatrix σ id
  have hB : B.det ∈ Set.range (SignType.cast : SignType → ℝ) :=
    det_mem_sign_range_of_interval B fun a =>
      ⟨fun i => hA (f (σ i)) (g a), fun {_ _ _} hij hjk =>
        hint _ _ _ (hs hij) (hs hjk) (g a)⟩
  have hp : B.submatrix σ.symm id = A.submatrix f g := by
    ext i j
    simp [B]
  rw [← hp, Matrix.det_permute]
  refine mul_mem_sign_range ?_ hB
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h | h
  · exact ⟨1, by rw [h]; simp⟩
  · exact ⟨-1, by rw [h]; simp⟩

/-- The massive rows give interval columns, and the massless rows are unit rows. -/
private theorem HasIntervalRows.isTotallyUnimodular {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ}
    (h : HasIntervalRows u) : (Matrix.of u).IsTotallyUnimodular := by
  classical
  obtain ⟨hbin, hunit, p, hp⟩ := h
  let Massive := {i : Fin N // u i (Fin.last L) = 1}
  let Massless := {i : Fin N // u i (Fin.last L) = 0}
  let A : Matrix Massive (Fin (L + 1)) ℝ := Matrix.of fun i => u i
  let B : Matrix Massless (Fin (L + 1)) ℝ := Matrix.of fun i => u i
  have hA : A.IsTotallyUnimodular := by
    apply isTotallyUnimodular_of_interval A (fun i => p i) (fun i => hbin i)
    intro i j k hij hjk a
    cases a using Fin.lastCases with
    | last => exact fun _ _ => j.property
    | cast a => exact hp i j k hij hjk i.property j.property k.property a
  have hAB := hA.fromRows_unitlike (B := B) (fun _ i => by
    obtain ⟨a, ha⟩ := hunit i i.property
    refine ⟨a.castSucc, 1, ?_⟩
    funext j
    cases j using Fin.lastCases with
    | last =>
      simpa [B, Pi.single_eq_of_ne (Fin.castSucc_lt_last a).ne'] using i.property
    | cast j =>
      simpa [B, LineCone.loopPart, Pi.single_apply] using congrFun ha j)
  let f (i : Fin N) : Massive ⊕ Massless :=
    if hi : u i (Fin.last L) = 1 then .inl ⟨i, hi⟩
    else .inr ⟨i, (hbin i (Fin.last L)).resolve_right hi⟩
  have hf : (Matrix.fromRows A B).submatrix f id = Matrix.of u := by
    ext i j
    simp only [Matrix.submatrix_apply, f, id_eq]
    split <;> rfl
  rw [← hf]
  exact hAB.submatrix f id

/-- A nonzero signed determinant has square one. -/
private theorem sq_eq_one_of_mem_sign_range {x : ℝ}
    (hx : x ∈ Set.range (SignType.cast : SignType → ℝ)) (hn : x ≠ 0) : x ^ 2 = 1 := by
  rcases mem_sign_range.mp hx with h | h | h <;> simp_all

/-- A nonzero full determinant forces a unit squared cofactor term in the mass sum. -/
private theorem interval_coeff_nonneg {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ}
    (hu : (Matrix.of u).IsTotallyUnimodular) (q : Fin (L + 1) → Fin N)
    (hq : Function.Injective q) :
    0 ≤ LineCone.coeff u (fun i => u i (Fin.last L) ^ 2) q := by
  let A : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ := Matrix.of fun i => u (q i)
  change 0 ≤ (∑ j, u (q j) (Fin.last L) ^ 2 * LineCone.minor u (q ∘ j.succAbove) ^ 2)
    - A.det ^ 2
  have hn (j : Fin (L + 1)) :
      0 ≤ u (q j) (Fin.last L) ^ 2 * LineCone.minor u (q ∘ j.succAbove) ^ 2 := by
    positivity
  apply sub_nonneg.mpr
  by_cases hz : A.det = 0
  · simpa [hz] using Finset.sum_nonneg (fun j _ => hn j)
  have hA : A.det ∈ Set.range (SignType.cast : SignType → ℝ) :=
    hu (L + 1) q id hq Function.injective_id
  have hexpand := LineCone.det_eq_sum_minor (u := u) q
  change A.det = _ at hexpand
  have hsum := hz
  rw [hexpand] at hsum
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hminor : LineCone.minor u (q ∘ j.succAbove) ∈
      Set.range (SignType.cast : SignType → ℝ) :=
    hu L (q ∘ j.succAbove) Fin.castSucc (hq.comp Fin.succAbove_right_injective)
      (Fin.castSucc_injective L)
  have hprod : u (q j) (Fin.last L) * LineCone.minor u (q ∘ j.succAbove) ≠ 0 := by
    intro h
    apply hj
    rw [mul_assoc, h, mul_zero]
  have hsq := sq_eq_one_of_mem_sign_range (mul_mem_sign_range (hu.apply _ _) hminor) hprod
  rw [mul_pow] at hsq
  rw [sq_eq_one_of_mem_sign_range hA hz, ← hsq]
  exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ j)

/-- **The signs for the masses on the shell**: with lines in the order of a word, mass `1` for those
with the external momentum and mass `0` for the others, the exponent has the right sign. -/
theorem HasIntervalRows.signs {L N : ℕ} {u : Fin N → Fin (L + 1) → ℝ} (hu : HasIntervalRows u) :
    LineCone.Signs u (fun i => u i (Fin.last L) ^ 2) := by
  intro q hq
  refine ⟨interval_coeff_nonneg (HasIntervalRows.isTotallyUnimodular hu) q hq, ?_⟩
  intro j hj _
  have hz := hj.1
  have hp := hj.2
  change 0 < u (q j) (Fin.last L) ^ 2 at hp
  simp [hz] at hp

end

end QED.FourLoop.GroupV

end
