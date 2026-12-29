/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.PathRows

/-!
# The test of a change of functions

`RowFunctions.IsChange` follows from one polynomial identity for each entry of the matrix. Finitely
many polynomials that are not zero have their real zeros in one finite set.
-/

open Finset Polynomial Matrix
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

@[expose] public section

namespace QED.FourLoop.Passage

/-- **One finite set for finitely many polynomials that are not zero**: outside of it none of them
vanishes. -/
theorem exists_finite_zeros (ps : List (List ℤ)) (h : ∀ p ∈ ps, ∃ c ∈ p, c ≠ 0) :
    ∃ bad : Finset ℝ, ∀ p ∈ ps, ∀ x : ℝ, x ∉ bad → evp p x ≠ 0 := by
  classical
  induction ps with
  | nil => exact ⟨∅, by simp⟩
  | cons p ps ih =>
    obtain ⟨B, hB⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h1 : polL p ≠ 0 := by
      obtain ⟨c, hc, h2⟩ := h p (List.mem_cons_self ..)
      clear h hB ih
      induction p with
      | nil => simp at hc
      | cons a p ih =>
        intro h3
        rcases List.mem_cons.1 hc with rfl | h4
        · exact h2 (by simpa [polL] using congrArg (fun q => q.coeff 0) h3)
        · refine ih h4 (Polynomial.ext fun k => ?_)
          have h5 := congrArg (fun q => q.coeff (k + 1)) h3
          simp only [polL_cons, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, coeff_zero] at h5
          rw [h5, coeff_zero]
    have h2 : (polL p).map (algebraMap ℤ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℝ).injective_int).2 h1
    refine ⟨B ∪ ((polL p).map (algebraMap ℤ ℝ)).roots.toFinset, fun q hq x hx => ?_⟩
    rw [Finset.mem_union, not_or] at hx
    rcases List.mem_cons.1 hq with rfl | hq
    · intro h3
      refine hx.2 (Multiset.mem_toFinset.2 ((mem_roots h2).2 ?_))
      rw [IsRoot.def, eval_map_algebraMap, aeval_polL, h3]
    · exact hB q hq x hx.1

variable {n : ℕ} {r : RowFunctions (n := n)} {e : Fin n → ℝ → ℝ} {m : Fin n → Fin n → ℝ → ℝ}
    {bad : Finset ℝ}

/-- **The test of the change** without denominators. For the row `i` of `S`, `E i` is a common
multiple of the leading coefficients `e k` of the functions `k` that occur in this row, `E i = e k
* c i k`. Then for every `j` `lead i * (E i * S' i j + ∑ k, S i k * m k j * c i k) = E i * ∑ k,
coef i k * S k j`. The set `bad` contains the zeros of the `E i` and of the leading coefficients of
the row (`exists_finite_zeros`). -/
theorem isChange_of_identity (E : Fin r.N → ℝ → ℝ) (c : Fin r.N → Fin n → ℝ → ℝ)
    (hE : ∀ i k x, r.S i k ≠ 0 → E i x = e k x * c i k x)
    (hlead : ∀ i : Fin r.N, ∀ x : ℝ, 0 < x → x ∉ bad → evp (eqLead r.D.sys i) x ≠ 0)
    (hbad : ∀ i : Fin r.N, ∀ x : ℝ, 0 < x → x ∉ bad → E i x ≠ 0)
    (h : ∀ (i : Fin r.N) (j : Fin n) (x : ℝ), evp (eqLead r.D.sys i) x *
        (E i x * aeval x (derivative (r.S i j)) + ∑ k, aeval x (r.S i k) * (m k j x * c i k x)) =
      E i x * ∑ k : Fin r.N, evp (eqCoef r.D.sys i k) x * aeval x (r.S k j)) :
          r.IsChange e m bad := by
  refine ⟨coeffs_eq hlead, fun x h0 hb s j => ?_⟩
  obtain ⟨i, a, ha⟩ := s
  obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
  have hL := hlead i x h0 hb
  have hE' := hbad i x h0 hb
  have h1 : (r.changeMatrix x * mat e m x) i j =
      (∑ k, aeval x (r.S i k) * (m k j x * c i k x)) / E i x := by
    rw [Matrix.mul_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : r.S i k = 0
    · simp [RowFunctions.changeMatrix, hk]
    · have h2 := hE i k x hk
      have h3 : e k x ≠ 0 := fun h4 => hE' (by rw [h2, h4, zero_mul])
      have h4 : c i k x ≠ 0 := fun h4 => hE' (by rw [h2, h4, mul_zero])
      change aeval x (r.S i k) * (m k j x / e k x) = _
      rw [h2]
      field_simp
  have h2 : ∑ k, mat (eqE r.D.sys) (eqM r.D.sys) x ⟨i, 0, ha⟩ k * r.changeMatrix x k.1 j =
      (∑ k : Fin r.N, evp (eqCoef r.D.sys i k) x * aeval x (r.S k j)) / evp (eqLead r.D.sys i) x :=
          by
    rw [Fintype.sum_sigma, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_one]
    change evp (eqCoef r.D.sys i k) x / evp (eqLead r.D.sys i) x * aeval x (r.S k j) = _
    ring
  rw [h2]
  change aeval x (derivative (r.S i j)) + (r.changeMatrix x * mat e m x) i j = _
  rw [h1]
  have h3 := h i j x
  generalize (∑ k, aeval x (r.S i k) * (m k j x * c i k x)) = A at h3 ⊢
  generalize (∑ k : Fin r.N, evp (eqCoef r.D.sys i k) x * aeval x (r.S k j)) = B at h3 ⊢
  generalize aeval x (derivative (r.S i j)) = s at h3 ⊢
  change s + A / E i x = B / evp (eqLead r.D.sys i) x
  generalize evp (eqLead r.D.sys i) x = L at h3 hL ⊢
  rw [eq_div_iff hL, ← mul_right_inj' hE', mul_comm (s + _) L, ← h3]
  field_simp

end QED.FourLoop.Passage
