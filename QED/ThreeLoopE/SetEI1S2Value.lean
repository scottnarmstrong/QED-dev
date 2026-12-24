/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartEval
public import QED.Polylog.HPLValues5
public import QED.ThreeLoopE.SetEI1S2

/-!
# The value of the swap test S2

The two orders of the iterated finite part of `s2F` differ by `-2 ζ(2) ζ(3)`: `s2_hasIterFP`, and
`s2_swap` in terms of `FP`. The primitive of the moments of the profiles is a formal sum of words of
weight 5. Its value at infinity follows from an integer combination of shuffle relations and of
values of harmonic polylogarithms at `1`; the kernel checks the combination.
-/

@[expose] public section

open Set Real Filter Topology QED.Polylog QED.Polylog.MwordSum QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- `72` times the sum over `k` of `-k! * [0 ^ (k + 1)] * S k`, the moments of the profiles. -/
def s2Mom (S : ℕ → MwordSum) : MwordSum :=
  mul [([[0]], [-1])] (S 0) ++ (mul [([[0, 0]], [-1])] (S 1) ++ mul [([[0, 0, 0]], [-2])] (S 2))

/-- The primitive. -/
def s2Prim : MwordSum :=
  push 1 1 (s2Mom s2A) ++ (push 0 1 (s2Mom s2B) ++ push 1 (-1) (s2Mom s2B))

/-- The certificate: products of words, pairs of words that differ in the first letter, and the
words with a factor `ζ(2)`. -/
def s2Cert : MwordSum :=
  ([([0], [0, 0, 1, 0], 48), ([0], [0, 0, 1, 1], -72), ([0], [1, 0, 1, 1], 48),
    ([1], [0, 0, 0, 1], 72), ([1], [0, 0, 1, 0], -24), ([1], [0, 0, 1, 1], 48),
    ([1], [0, 1, 0, 1], -12), ([1], [1, 0, 0, 1], -60), ([1], [1, 0, 1, 1], -48),
    ([0, 0], [1, 0, 0], 12), ([0, 1], [0, 0, 0], -36), ([0, 1], [1, 0, 1], 12),
    ([1, 0], [1, 1, 0], 24), ([1, 0], [0, 0, 1], 24), ([1, 0], [0, 1, 0], -36)] :
      List (List ℕ × List ℕ × ℤ)).flatMap (fun p => mul [([p.1], [p.2.2])] [([p.2.1], [1])]) ++
  (([([0, 0, 0, 1], 144), ([0, 0, 1, 1], 72), ([0, 1, 1, 1], -144), ([1, 0, 0, 1], -120),
    ([1, 0, 1, 1], -96)] : List (List ℕ × ℤ)).flatMap
      (fun p => [([0 :: p.1], [p.2]), ([1 :: p.1], [-p.2])]) ++
  [([[0, 0, 1], [0, 1]], [-36]), ([[0, 1, 0], [0, 1]], [-36]), ([[1, 0, 0], [0, 1]], [-108]),
    ([[1, 0, 1], [0, 1]], [144]), ([[1, 1, 0], [0, 1]], [144])])

theorem s2_checkCert : equal s2Prim s2Cert = true := by decide +kernel

theorem s2Cert_value : value 0 s2Bit (fun w => mwordInf (w.map s2Bit)) s2Cert =
    72 * (-2 * (π ^ 2 / 6) * zeta3) := by
  have hM : Mult fun w => mwordInf (w.map s2Bit) := ⟨by simp, fun a b => by
    rw [mwordInf_mul _ _ (s2Bit_nonneg a) (s2Bit_nonneg b), s2_shuffle_map, List.map_map]; rfl⟩
  have z2 : mwordInf [0, 0] = 0 := mwordInf_zeros (by simp [MwordZeros]) (by simp)
  have z3 : mwordInf [0, 0, 0] = 0 := mwordInf_zeros (by simp [MwordZeros]) (by simp)
  have a1 := mwordInf_mul [0] [1, 0] (by simp) (by simp)
  have a2 := mwordInf_mul [1] [0, 1] (by simp) (by simp)
  have a3 := mwordInf_mul [1] [1, 0] (by simp) (by simp)
  simp [shuffle, shuffleAux, mwordInf_c0, mwordInf_c1, mwordInf_c010, mwordInf_c011] at a1 a2 a3
  have b1 := mwordInf_sub [false, false, false]
  have b2 := mwordInf_sub [false, false, true]
  have b3 := mwordInf_sub [false, true, true]
  have b4 := mwordInf_sub [true, false, false]
  have b5 := mwordInf_sub [true, false, true]
  simp [mwordBit, mwordSubst, hpl_zero_zero_zero_zero_one_at_one,
    hpl_zero_zero_zero_one_one_at_one, hpl_zero_zero_one_zero_one_at_one,
    hpl_zero_one_zero_zero_one_at_one, hpl_zero_zero_one_one_one_at_one,
    hpl_zero_one_zero_one_one_at_one, hpl_zero_one_one_zero_one_at_one,
    hpl_zero_one_one_one_one_at_one] at b1 b2 b3 b4 b5
  have c1 : mwordInf [1, 0, 1] = -2 * zeta3 := by linarith
  have c2 : mwordInf [1, 1, 0] = zeta3 := by linarith
  have c3 : mwordInf [1, 0, 0] = 0 := by linarith
  simp only [s2Cert, List.flatMap_cons, List.flatMap_nil, value_append, mul_value _ _ hM]
  simp [keyValue, s2Bit, mwordInf_c0, mwordInf_c1, mwordInf_c01, mwordInf_c10, z2, z3, c1, c2, c3,
    mwordInf_c001, mwordInf_c010]
  linarith

theorem s2_push_hasDerivAt (i : ℕ) (m : ℤ) (S : MwordSum) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => s2Val 0 v (push i m S)) (m * (v + s2Bit i)⁻¹ * s2Val 0 v S) v := by
  induction S with
  | nil => simpa [push, s2Val] using hasDerivAt_const v (0 : ℝ)
  | cons p S ih =>
    refine ((((mword_hasDerivAt (s2Bit_nonneg (i :: p.1.headD [])) hv).mul_const
      (p.1.tail.map fun w => mwordInf (w.map s2Bit)).prod).const_mul
        (poly 0 (p.2.map (m * ·)))).add ih).congr_deriv ?_
    simp only [s2Val, value_cons, keyValue, poly_map_mul]
    ring

theorem s2Val_reg {l : Filter ℝ} {Φ : List ℕ → ℝ}
    (h : ∀ w : List ℕ, MwordReg l (mword (w.map s2Bit)) (Φ w)) (S : MwordSum) :
    MwordReg l (fun v => s2Val 0 v S) (value 0 s2Bit Φ S) := by
  induction S with
  | nil => simpa [s2Val] using mwordReg_const l 0
  | cons p S ih => exact ((mwordReg_const l _).mul ((h _).mul (mwordReg_const l _))).add ih

theorem s2_push_zero (i : ℕ) (m : ℤ) (S : MwordSum) :
    value 0 s2Bit (fun w => if w.map s2Bit = [] then 1 else 0) (push i m S) = 0 := by
  induction S with
  | nil => rfl
  | cons p S ih => simpa [push, keyValue] using ih

/-- The sum of the moments of the profiles. -/
theorem s2_moments : ∑ k ∈ Finset.range 3, FP (fun v => s2H k v * (-log v) ^ (k + 1) / (k + 1)) =
    -2 * (π ^ 2 / 6) * zeta3 := by
  obtain ⟨m, -, H⟩ := s2_swapDecomp
  have hE (k : ℕ) : ClassE fun v => s2H k v * (-log v) ^ (k + 1) / (k + 1) :=
    (((H.1 k).mul (classE_log_pow (k + 1))).const_mul ((-1) ^ (k + 1) / (k + 1))).congr
      fun v _ => by rw [neg_pow (log v)]; ring
  have hf := hasFP_finset_sum (Finset.range 3) fun k _ => (hE k).fpable.hasFP
  have h := hasFP_of_primitive (F := fun v => 1 / 72 * s2Val 0 v s2Prim) (fun v hv => ?_) hf.fpable
    ((s2Val_reg (fun w => mword_reg_zero (s2Bit_nonneg w)) _).const_mul _)
    ((s2Val_reg (fun w => mword_reg_atTop (s2Bit_nonneg w)) _).const_mul _)
  · refine hf.unique ?_
    rw [value_eq_of_equal s2_checkCert, s2Cert_value, s2Prim] at h
    simpa only [value_append, s2_push_zero, add_zero, mul_zero, sub_zero, one_div, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel_left₀] using h
  · have hm (S : ℕ → MwordSum) : s2Val 0 v (s2Mom S) = -log v * s2Val 0 v (S 0) -
        log v ^ 2 / 2 * s2Val 0 v (S 1) - log v ^ 3 / 3 * s2Val 0 v (S 2) := by
      simp only [s2Mom, s2Val_append, s2Val_mul hv]
      simp [keyValue, s2Bit, mword, mwordK, MwordZeros, Nat.factorial]
      ring
    have hd := ((s2_push_hasDerivAt 1 1 (s2Mom s2A) hv).add ((s2_push_hasDerivAt 0 1 (s2Mom s2B)
      hv).add (s2_push_hasDerivAt 1 (-1) (s2Mom s2B) hv))).const_mul (1 / 72)
    simp only [s2Prim, s2Val_append]
    refine hd.congr_deriv ?_
    have h0 := s2H_eq 0 v (show 0 < 3 by simp)
    have h1 := s2H_eq 0 v (show 1 < 3 by simp)
    have h2 := s2H_eq 0 v (show 2 < 3 by simp)
    have e : ∑ k ∈ Finset.range 3, s2H k v * (-log v) ^ (k + 1) / (k + 1) = 1 / 72 *
        (v / (v + 1) * s2Val 0 v (s2Mom s2A) + 1 / (v + 1) * s2Val 0 v (s2Mom s2B)) := by
      simp only [hm, Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      linear_combination -log v * h0 - log v ^ 2 / 2 * h1 - log v ^ 3 / 3 * h2
    rw [e]
    simp [s2Bit]
    field_simp
    ring

/-- **The swap test S2.** Both iterated finite parts of the 201-term function `s2F` exist, first
`t`, then `q`, and first `q`, then `t`; their difference is `-2 ζ(2) ζ(3)`. -/
theorem s2_hasIterFP : ∃ A B : ℝ, HasIterFP s2F A ∧ HasIterFP (fun q t => s2F t q) B ∧
    A - B = -2 * (π ^ 2 / 6) * zeta3 := by
  obtain ⟨m, hm, H⟩ := s2_swapDecomp
  obtain ⟨A, B, hA, hB, h⟩ := H.hasIterFP
  refine ⟨A, B, hA, hB, h.trans ?_⟩
  rw [← Finset.sum_subset (Finset.range_mono (show 3 ≤ m + 1 by omega)) fun k _ hk => ?_]
  · exact s2_moments
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (Finset.mem_range.not.1 hk))
    rw [Nat.add_comm]
    simpa [s2H] using hasFP_zero.fp_eq

/-- The swap test S2 in terms of `FP`; the finite parts exist. -/
theorem s2_swap : (∀ᵐ q ∂dlogMeasure, FPable fun t => s2F t q) ∧
    FPable (fun q => FP fun t => s2F t q) ∧ (∀ᵐ t ∂dlogMeasure, FPable fun q => s2F t q) ∧
    FPable (fun t => FP fun q => s2F t q) ∧
    (FP fun q => FP fun t => s2F t q) - (FP fun t => FP fun q => s2F t q) =
      -2 * (π ^ 2 / 6) * zeta3 := by
  obtain ⟨A, B, hA, hB, h⟩ := s2_hasIterFP
  obtain ⟨a1, a2, a3⟩ := hA.fp_eq
  obtain ⟨b1, b2, b3⟩ := hB.fp_eq
  exact ⟨a1, a2, b1, b2, by rw [a3, b3, h]⟩

end QED.ThreeLoopE

end
