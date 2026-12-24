/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomOperator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights of the reduced numerator monomials

`domGood r` is spanned by the monomials which contain `B₈` or stay within the range of the
margin estimate when their weights grow by at most `r`. Each letter lowers `r` by at most its own
weight, two for a square of a loop momentum and one for a letter linear in the loop momenta.
-/

public section

open MvPolynomial

namespace QED.ChainProof.SetDModel

/-- Exponents accepted by the margin estimate with a reserve `r`. -/
@[expose] def DomSafe (r : ℕ) (e : Fin 11 → ℕ) : Prop :=
  1 ≤ e 8 ∨ (2 * e 0 + (e 2 + e 3) + r ≤ 2 * e 6 + 7 ∧ 2 * e 1 + (e 2 + e 4) + r ≤ 2 * e 7 + 5 ∧
    2 * e 0 + (e 2 + e 3) + (2 * e 1 + (e 2 + e 4)) + 2 * e 5 + r ≤ 9 ∧ 2 * e 5 + r ≤ 7 ∧
    1 ≤ 2 * e 0 + (e 2 + e 3) + (2 * e 1 + (e 2 + e 4)))

/-- The span of the accepted monomials with a reserve `r`. -/
@[expose] noncomputable def domGood (r : ℕ) : Submodule ℤ DomRing :=
  Submodule.span ℤ {P | ∃ e, DomSafe r e ∧ P = domPower e}

/-- Exponents raising the weights by at most `d`. -/
private def Rise (d : ℕ) (a : Fin 11 → ℕ) : Prop :=
  2 * a 0 + (a 2 + a 3) ≤ 2 * a 6 + d ∧ 2 * a 1 + (a 2 + a 4) ≤ 2 * a 7 + d ∧
    2 * a 0 + (a 2 + a 3) + (2 * a 1 + (a 2 + a 4)) + 2 * a 5 ≤ d

private noncomputable def low (d : ℕ) : Submodule ℤ DomRing :=
  Submodule.span ℤ {P | ∃ a, Rise d a ∧ P = domPower a}

theorem domPower_mul (a b : Fin 11 → ℕ) : domPower a * domPower b = domPower (a + b) := by
  simp only [domPower, ← Finset.prod_mul_distrib, ← pow_add, Pi.add_apply]

theorem domPower_single (k : Fin 11) : domPower (Pi.single k 1) = X k := by
  rw [domPower, Finset.prod_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem domPower_zero : domPower 0 = 1 := by simp [domPower]

theorem domPower_mem_good {r : ℕ} {e : Fin 11 → ℕ} (h : DomSafe r e) : domPower e ∈ domGood r :=
  Submodule.subset_span ⟨e, h, rfl⟩

theorem domGood_mono {r s : ℕ} (h : r ≤ s) : domGood s ≤ domGood r := by
  refine Submodule.span_mono ?_
  rintro _ ⟨e, he, rfl⟩
  refine ⟨e, ?_, rfl⟩
  unfold DomSafe at *
  omega

private theorem low_mul {c d : ℕ} {P Q : DomRing} (hP : P ∈ low c) (hQ : Q ∈ low d) :
    P * Q ∈ low (c + d) := by
  refine Submodule.span_induction₂ (p := fun P Q _ _ => P * Q ∈ low (c + d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hP hQ
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine Submodule.subset_span ⟨a + b, ?_, domPower_mul a b⟩
    simp only [Rise, Pi.add_apply] at *
    omega
  · intro Q _; simp
  · intro P _; simp
  · intro P P' Q _ _ _ h h'; rw [add_mul]; exact add_mem h h'
  · intro P Q Q' _ _ _ h h'; rw [mul_add]; exact add_mem h h'
  · intro n P Q _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  · intro n P Q _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

private theorem good_mul {r d : ℕ} {P Q : DomRing} (hP : P ∈ low d) (hQ : Q ∈ domGood (r + d)) :
    P * Q ∈ domGood r := by
  refine Submodule.span_induction₂ (p := fun P Q _ _ => P * Q ∈ domGood r) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hP hQ
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [domPower_mul]
    refine domPower_mem_good ?_
    simp only [Rise, DomSafe, Pi.add_apply] at *
    omega
  · intro Q _; simp
  · intro P _; simp
  · intro P P' Q _ _ _ h h'; rw [add_mul]; exact add_mem h h'
  · intro P Q Q' _ _ _ h h'; rw [mul_add]; exact add_mem h h'
  · intro n P Q _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  · intro n P Q _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

private theorem low_X (k : Fin 11) (d : ℕ) (h : Rise d (Pi.single k 1)) : (X k : DomRing) ∈ low d :=
  Submodule.subset_span ⟨_, h, (domPower_single k).symm⟩

private theorem low_mono {c d : ℕ} (h : c ≤ d) : low c ≤ low d := by
  refine Submodule.span_mono ?_
  rintro _ ⟨e, he, rfl⟩
  refine ⟨e, ?_, rfl⟩
  unfold Rise at *
  omega

private theorem low_one : (1 : DomRing) ∈ low 0 :=
  Submodule.subset_span ⟨0, by simp [Rise], domPower_zero.symm⟩

private theorem low_two : (2 : DomRing) ∈ low 0 := by
  have := add_mem low_one low_one
  rwa [one_add_one_eq_two] at this

private theorem rise_single : ∀ k : Fin 11,
    Rise (if k = 3 ∨ k = 4 then 1 else if k ≤ 2 ∨ k = 5 then 2 else 0) (Pi.single k 1) := by
  unfold Rise
  decide

private theorem low_X0 : (X 0 : DomRing) ∈ low 2 := low_X 0 2 (rise_single 0)
private theorem low_X1 : (X 1 : DomRing) ∈ low 2 := low_X 1 2 (rise_single 1)
private theorem low_X2 : (X 2 : DomRing) ∈ low 2 := low_X 2 2 (rise_single 2)
private theorem low_X3 : (X 3 : DomRing) ∈ low 1 := low_X 3 1 (rise_single 3)
private theorem low_X4 : (X 4 : DomRing) ∈ low 1 := low_X 4 1 (rise_single 4)

private theorem square_eq (a b c : DomRing) : domSquare a b c =
    a * a * X 0 + b * b * X 1 + 2 * a * b * X 2 + 2 * a * c * X 3 + 2 * b * c * X 4 - c * c := by
  unfold domSquare
  ring

private theorem low_mul_zero {x y : DomRing} (hx : x ∈ low 0) (hy : y ∈ low 0) :
    x * y ∈ low 0 := by
  have h := low_mul hx hy
  rwa [Nat.add_zero] at h

private theorem low_mul_two {x y : DomRing} (hx : x ∈ low 0) (hy : y ∈ low 2) :
    x * y ∈ low 2 := by
  have h := low_mul hx hy
  rwa [Nat.zero_add] at h

private theorem low_mul_one {x y : DomRing} (hx : x ∈ low 0) (hy : y ∈ low 1) :
    x * y ∈ low 2 := by
  have h := low_mul hx hy
  rw [Nat.zero_add] at h
  exact low_mono (by norm_num) h

private theorem low_square {a b c : DomRing} (ha : a ∈ low 0) (hb : b ∈ low 0) (hc : c ∈ low 0) :
    domSquare a b c ∈ low 2 := by
  have h2a := low_mul_zero low_two ha
  have h2b := low_mul_zero low_two hb
  have t1 := low_mul_two (low_mul_zero ha ha) low_X0
  have t2 := low_mul_two (low_mul_zero hb hb) low_X1
  have t3 := low_mul_two (low_mul_zero h2a hb) low_X2
  have t4 := low_mul_one (low_mul_zero h2a hc) low_X3
  have t5 := low_mul_one (low_mul_zero h2b hc) low_X4
  have t6 := low_mono (show 0 ≤ 2 by norm_num) (low_mul_zero hc hc)
  rw [square_eq]
  exact sub_mem (add_mem (add_mem (add_mem (add_mem t1 t2) t3) t4) t5) t6

/-- The weight of a letter. -/
@[expose] def domLetterWeight : Fin 11 → ℕ := ![2, 2, 2, 1, 1, 2, 2, 2, 0, 0, 0]

private theorem low_mult (k : Fin 11) (hk : k ≠ 8) : domMult k ∈ low (domLetterWeight k) := by
  have h0 := low_X 0 2 (rise_single 0)
  have h1 := low_X 1 2 (rise_single 1)
  have h2 := low_X 2 2 (rise_single 2)
  have h3 := low_X 3 1 (rise_single 3)
  have h4 := low_X 4 1 (rise_single 4)
  have h5 := low_X 5 2 (rise_single 5)
  have h6 := low_X 6 0 (rise_single 6)
  have h7 := low_X 7 0 (rise_single 7)
  have h8 := low_X 8 0 (rise_single 8)
  have h9 := low_X 9 0 (rise_single 9)
  have h10 := low_X 10 0 (rise_single 10)
  have h02 : low 0 ≤ low 2 := low_mono (by norm_num)
  have hu := low_mul h9 h5
  have h22 := low_mul low_two h2
  have h23 := low_mul (neg_mem low_two) h3
  have h24 := low_mul low_two h4
  have h68 := add_mem h6 h8
  fin_cases k
  · exact h0
  · exact h1
  · exact add_mem (add_mem h0 h1) h22
  · exact h23
  · exact sub_mem h23 h24
  · exact add_mem (add_mem (low_square (sub_mem h68 low_one) (neg_mem h7) (neg_mem h8))
      (h02 low_one)) hu
  · exact add_mem (add_mem (low_square h68 (neg_mem h7) (neg_mem h8)) (h02 low_one)) hu
  · exact add_mem (add_mem (low_square h68 (sub_mem low_one h7) (neg_mem h8)) (h02 low_one)) hu
  · exact absurd rfl hk
  · exact h9
  · exact h10

/-- Lower one exponent. -/
@[expose] def domLowerExp (e : Fin 11 → ℕ) (v : Fin 11) : Fin 11 → ℕ :=
  Function.update e v (e v - 1)

theorem domPower_split (e : Fin 11 → ℕ) (v : Fin 11) (h : 1 ≤ e v) :
    domPower e = domPower (domLowerExp e v) * X v := by
  rw [← domPower_single v, domPower_mul]
  congr 1
  funext j
  by_cases hj : j = v
  · subst hj; simp [domLowerExp, Nat.sub_add_cancel h]
  · simp [domLowerExp, Function.update_of_ne hj, Pi.single_eq_of_ne hj]

/-- The derivation of a letter on a monomial. -/
theorem domDeriv_power (k : Fin 11) (e : Fin 11 → ℕ) :
    domDeriv k (domPower e) = ∑ v, e v • (domPower (domLowerExp e v) * domDeriv k (X v)) := by
  have key (s : Finset (Fin 11)) : domDeriv k (∏ j ∈ s, X j ^ e j) =
      ∑ v ∈ s, e v • ((∏ j ∈ s, X j ^ domLowerExp e v j) * domDeriv k (X v)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : ∀ v ∈ s, (∏ j ∈ insert a s, (X j : DomRing) ^ domLowerExp e v j) =
          X a ^ e a * ∏ j ∈ s, X j ^ domLowerExp e v j := fun v hv => by
        rw [Finset.prod_insert ha, domLowerExp,
          Function.update_of_ne (fun h => ha (h ▸ hv) : a ≠ v)]
      have h2 : (∏ j ∈ insert a s, (X j : DomRing) ^ domLowerExp e a j) =
          X a ^ (e a - 1) * ∏ j ∈ s, X j ^ e j := by
        rw [Finset.prod_insert ha, domLowerExp, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (fun h => ha (h ▸ hj) : j ≠ a)]
      rw [Finset.prod_insert ha, Finset.sum_insert ha, domDeriv_mul, ih, h2,
        Derivation.leibniz_pow, Finset.mul_sum, add_comm]
      congr 1
      · simp only [nsmul_eq_mul, smul_eq_mul]
        ring
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [h1 v hv]
        simp only [nsmul_eq_mul]
        ring
  exact key Finset.univ

private theorem deriv_other {k v : Fin 11} (hv : v ≠ 5 ∧ v ≠ 6 ∧ v ≠ 7 ∧ v ≠ 8) :
    domDeriv k (X v) = 0 := by
  rw [domDeriv_X]
  obtain ⟨h5, h6, h7, h8⟩ := hv
  fin_cases v <;> first | rfl | exact absurd rfl h5 | exact absurd rfl h6 | exact absurd rfl h7 |
    exact absurd rfl h8

private theorem deriv_good {k : Fin 11} (hk : k = 5 ∨ k = 6 ∨ k = 7) {r : ℕ} {Q : DomRing}
    (hQ : Q ∈ domGood (r + 2)) : domDeriv k Q ∈ domGood r := by
  refine Submodule.span_induction (p := fun Q _ => domDeriv k Q ∈ domGood r) ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨e, he, rfl⟩
    rw [domDeriv_power]
    refine sum_mem fun v _ => ?_
    rcases Nat.eq_zero_or_pos (e v) with h0 | h0
    · rw [h0, zero_smul]; exact zero_mem _
    refine nsmul_mem ?_ _
    -- raising `u` alone, and raising `u` while lowering `v`
    have hup : domPower (domLowerExp e v) * (X 5 * X v) ∈ domGood r := by
      rw [mul_comm (X 5), ← mul_assoc, ← domPower_split e v h0, ← domPower_single 5, domPower_mul]
      refine domPower_mem_good ?_
      simp only [DomSafe, Pi.add_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ite_false,
        ite_true] at *
      omega
    have hdown (hv : v = 6 ∨ v = 7) : domPower (domLowerExp e v) * X 5 ∈ domGood r := by
      rw [← domPower_single 5, domPower_mul]
      refine domPower_mem_good ?_
      rcases hv with rfl | rfl <;>
      · simp only [DomSafe, Pi.add_apply, Pi.single_apply, domLowerExp, Function.update_apply,
          Fin.isValue, Fin.reduceEq, ite_false, ite_true] at *
        omega
    by_cases hv : v ≠ 5 ∧ v ≠ 6 ∧ v ≠ 7 ∧ v ≠ 8
    · rw [deriv_other hv, mul_zero]; exact zero_mem _
    have hv' : v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by
      by_contra h
      push Not at h
      exact hv h
    have hdiff (hv : v = 6 ∨ v = 7) :
        domPower (domLowerExp e v) * (X 5 * (X v - 1)) ∈ domGood r := by
      rw [mul_sub, mul_one, mul_sub]
      exact sub_mem hup (hdown hv)
    rw [domDeriv_X]
    rcases hv' with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl
    · change _ * (X 5 ^ 2) ∈ _; rw [pow_two]; exact hup
    · change _ * (X 5 ^ 2) ∈ _; rw [pow_two]; exact hup
    · change _ * (X 5 ^ 2) ∈ _; rw [pow_two]; exact hup
    · exact hdiff (.inl rfl)
    · exact hup
    · exact hup
    · exact hup
    · exact hup
    · exact hdiff (.inr rfl)
    · exact hup
    · exact hup
    · exact hup
  · rw [map_zero]; exact zero_mem _
  · intro P Q _ _ h h'; rw [map_add]; exact add_mem h h'
  · intro n P _ h; rw [(domDeriv k).map_smul]; exact Submodule.smul_mem _ _ h

/-- Every letter except 8 lowers the reserve by at most its weight. -/
theorem domLetter_mem_good {k : Fin 11} (hk : k ≠ 8) {r : ℕ} {Q : DomRing}
    (hQ : Q ∈ domGood (r + domLetterWeight k)) : domLetter k Q ∈ domGood r := by
  rw [domLetter_apply]
  refine add_mem (good_mul (low_mult k hk) hQ) ?_
  by_cases h : k = 5 ∨ k = 6 ∨ k = 7
  · have hw : domLetterWeight k = 2 := by rcases h with rfl | rfl | rfl <;> rfl
    rw [hw] at hQ
    exact deriv_good h hQ
  · have hs : domSlope k = 0 := by
      push Not at h
      obtain ⟨h5, h6, h7⟩ := h
      fin_cases k <;> first | rfl | exact absurd rfl h5 | exact absurd rfl h6 |
        exact absurd rfl h7 | exact absurd rfl hk
    rw [domDeriv_eq_zero hs]
    exact zero_mem _

private theorem letter_pow_good {k : Fin 11} (hk : k ≠ 8) (n : ℕ) {r : ℕ} {Q : DomRing}
    (hQ : Q ∈ domGood (r + n * domLetterWeight k)) : (domLetter k ^ n) Q ∈ domGood r := by
  induction n generalizing r with
  | zero => simpa using hQ
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine domLetter_mem_good hk (ih ?_)
    convert hQ using 2
    ring

/-- A word without the letter 8 lowers the reserve by at most its weight. -/
theorem domWord_mem_good {n : Fin 11 → ℕ} (h8 : n 8 = 0) {Q : DomRing}
    (hQ : Q ∈ domGood (∑ k, n k * domLetterWeight k)) :
    domWord (domPower n) Q ∈ domGood 0 := by
  have key (l : List (Fin 11)) (hl : 8 ∉ l) (r : ℕ) (Q : DomRing)
      (hQ : Q ∈ domGood (r + (l.map fun k => n k * domLetterWeight k).sum)) :
      (l.map fun k => domLetter k ^ n k).prod Q ∈ domGood r := by
    induction l generalizing r with
    | nil => simpa using hQ
    | cons k l ih =>
      rw [List.mem_cons, not_or] at hl
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      refine letter_pow_good (Ne.symm hl.1) _ (ih hl.2 _ ?_)
      rw [List.map_cons, List.sum_cons] at hQ
      rwa [add_assoc]
  have he : domWord (domPower n) =
      (([0, 1, 2, 3, 4, 5, 6, 7, 9, 10] : List (Fin 11)).map fun k => domLetter k ^ n k).prod := by
    have hp : domPower n =
        (([0, 1, 2, 3, 4, 5, 6, 7, 9, 10] : List (Fin 11)).map fun k => X k ^ n k).prod := by
      rw [domPower, Fin.prod_univ_def, show List.finRange 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
        from rfl]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h8, pow_zero, one_mul]
    rw [hp, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_pow, domWord_X]
  rw [he]
  refine key _ (by decide) 0 Q ?_
  convert hQ using 2
  rw [Fin.sum_univ_def, show List.finRange 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h8, zero_mul, zero_add]

end QED.ChainProof.SetDModel
