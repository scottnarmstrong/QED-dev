/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cDomExp
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The class of numerator monomials in the size letters

The means and the half covariances of a two-loop vertex block with a four-line core are bounded by
monomials in nine letters: `u, v, w` for the inverses of `V`, `W`, `T`, the fractions `a, b, c` of
the core, the electron fractions `Y`, `Z` of the blocks and the coupling `G`. All letters but the
first three are at most `1`.

`ovClsOk` checks that every monomial which satisfies the facts on the numerator is bounded by the
letter monomials of a given short list.
-/

public section

namespace QED.ThreeLoopE.SetEOv

/-! ### Products and powers of bounds -/

/-- All sums of an exponent vector of `P` and one of `Q`. -/
@[expose] def ovProd (P Q : List (List ℤ)) : List (List ℤ) := P.flatMap fun e => Q.map (ovAdd e)

/-- The pure powers of a list. -/
@[expose] def ovPow (P : List (List ℤ)) (n : ℕ) : List (List ℤ) := P.map (ovSmul (Int.ofNat n))

section

variable {ι : Type*} {S : Set ι} {L : ι → List ℝ} {f g : ι → ℝ} {P Q : List (List ℤ)}

theorem ovSum_append (P Q : List (List ℤ)) (l : List ℝ) :
    ovSum (P ++ Q) l = ovSum P l + ovSum Q l := by simp [ovSum]

theorem ovSum_prod (P Q : List (List ℤ)) (l : List ℝ) :
    ovSum (ovProd P Q) l = ovSum P l * ovSum Q l := by
  induction P with
  | nil => simp [ovProd]
  | cons e P ih =>
    have h1 : ovSum (Q.map (ovAdd e)) l = ovMon e l * ovSum Q l := by
      clear ih
      induction Q with
      | nil => simp
      | cons e' Q ih' => simp [ovMon_add, ih', mul_add]
    have h2 : ovProd (e :: P) Q = Q.map (ovAdd e) ++ ovProd P Q := by simp [ovProd]
    rw [h2, ovSum_append, h1, ih, ovSum_cons, add_mul]

theorem OvLe.mul (hf : OvLe S L f P) (hg : OvLe S L g Q) (g0 : ∀ i ∈ S, 0 ≤ g i) :
    OvLe S L (fun i => f i * g i) (ovProd P Q) := by
  obtain ⟨C, hC, b⟩ := hf
  obtain ⟨D, hD, b'⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, fun i hi => ?_⟩
  have h1 := mul_le_mul (b i hi) (b' i hi) (g0 i hi) (mul_nonneg hC (ovSum_nonneg P (L i)))
  rw [ovSum_prod]
  linarith

theorem ovMon_smul (n : ℕ) (e : List ℤ) (l : List ℝ) :
    ovMon (ovSmul (Int.ofNat n) e) l = ovMon e l ^ n := by
  rw [ovMon, ovDot_smul, ovMon, ← Real.exp_nat_mul]; simp

private theorem sum_pow_le (P : List (List ℤ)) (n : ℕ) (l : List ℝ) :
    ovSum P l ^ n ≤ (2 : ℝ) ^ (n * P.length) * ovSum (ovPow P n) l + (if n = 0 then 1 else 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := ovSum_nonneg (ovPow P 0) l
    simpa using this
  have h0 : n ≠ 0 := hn.ne'
  simp only [h0, ite_false, add_zero]
  induction P with
  | nil => simp [h0, ovPow]
  | cons e P ih =>
    have e0 := (ovMon_pos e l).le
    have s0 := ovSum_nonneg P l
    have p0 := ovSum_nonneg (ovPow P n) l
    have h1 := add_pow_le e0 s0 n
    have h2 : (2 : ℝ) ^ (n - 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
    have e1 : ovSum (ovPow (e :: P) n) l = ovMon e l ^ n + ovSum (ovPow P n) l := by
      simp only [ovPow, List.map_cons, ovSum_cons, ovMon_smul]
    have h3 : (1 : ℝ) ≤ 2 ^ (n * P.length) := one_le_pow₀ (by norm_num)
    have e2 : (2 : ℝ) ^ (n * (e :: P).length) = 2 ^ n * 2 ^ (n * P.length) := by
      rw [← pow_add]; congr 1; simp [mul_add, add_comm]
    rw [ovSum_cons, e1, e2]
    have h4 : ovMon e l ^ n + ovSum P l ^ n ≤
        2 ^ (n * P.length) * (ovMon e l ^ n + ovSum (ovPow P n) l) := by
      have : ovMon e l ^ n ≤ 2 ^ (n * P.length) * ovMon e l ^ n :=
        le_mul_of_one_le_left (by positivity) h3
      rw [mul_add]; linarith
    calc _ ≤ 2 ^ (n - 1) * (ovMon e l ^ n + ovSum P l ^ n) := h1
      _ ≤ 2 ^ n * (ovMon e l ^ n + ovSum P l ^ n) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 2 ^ n * (2 ^ (n * P.length) * (ovMon e l ^ n + ovSum (ovPow P n) l)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring

theorem OvLe.pow (hf : OvLe S L f P) (f0 : ∀ i ∈ S, 0 ≤ f i) {n : ℕ} (hn : n ≠ 0) :
    OvLe S L (fun i => f i ^ n) (ovPow P n) := by
  obtain ⟨C, hC, b⟩ := hf
  refine ⟨C ^ n * 2 ^ (n * P.length), by positivity, fun i hi => ?_⟩
  have h1 := pow_le_pow_left₀ (f0 i hi) (b i hi) n
  have h2 := sum_pow_le P n (L i)
  simp only [hn, ite_false, add_zero] at h2
  rw [mul_pow] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hC n)
  simp only
  linarith

/-- Multiplication by the powers of a bounded quantity; the zeroth power is skipped. -/
@[expose] def ovMulPow (P : List (List ℤ)) (n : ℕ) (Q : List (List ℤ)) : List (List ℤ) :=
  bif Nat.beq n 0 then Q else ovProd (ovPow P n) Q

theorem OvLe.mulPow (hf : OvLe S L f P) (f0 : ∀ i ∈ S, 0 ≤ f i) (hg : OvLe S L g Q)
    (g0 : ∀ i ∈ S, 0 ≤ g i) (n : ℕ) : OvLe S L (fun i => f i ^ n * g i) (ovMulPow P n Q) := by
  unfold ovMulPow
  cases h : Nat.beq n 0 with
  | true =>
    have h0 : n = 0 := Nat.eq_of_beq_eq_true h
    simpa [h0] using hg
  | false =>
    have h0 : n ≠ 0 := fun h' => by rw [h'] at h; exact absurd h (by decide)
    exact (hf.pow f0 h0).mul hg g0

theorem OvLe.of_const {K : ℝ} (hK : 0 ≤ K) (h : ∀ i ∈ S, f i ≤ K) : OvLe S L f [[]] :=
  ⟨K, hK, fun i hi => by simpa [ovMon, ovDot] using h i hi⟩

end

/-! ### The letters -/

/-- The sizes of the six covariances `c₁₁, c₁₂, c₁₃, c₂₂, c₂₃, c₃₃`; `1, 2, 3` stand for `k₁`, the
core momentum and `k₃`. -/
@[expose] def ovSz : ℕ → List (List ℤ)
  | 3 => [[0, 0, 1]]
  | 4 => [[0, 0, 1, 0, 1], [0, 0, 1, 0, 0, 1, 0, 1]]
  | 5 => [[0, 0, 1, 0, 0, 0, 0, 1]]
  | 6 => [[1], [0, 0, 1, 0, 2], [0, 1, 0, 0, 0, 2], [0, 0, 1, 0, 0, 2, 0, 2]]
  | 7 => [[0, 0, 1, 0, 1, 0, 0, 1], [0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 1, 0, 2]]
  | 8 => [[0, 1], [0, 0, 1, 0, 0, 0, 0, 2]]
  | 0 => [[0, 0, 0, 0, 0, 0, 0, 0, 1]]
  | 1 => [[0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1, 1],
      [0, 0, 0, 0, 0, 1, 0, 1, 1]]
  | _ => [[0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 1]]

/-- The sizes of the parts of `c₂₂, c₂₃, c₃₃` which come from the last block. -/
@[expose] def ovSzT : ℕ → List (List ℤ)
  | 6 => [[0, 0, 1, 0, 2], [0, 0, 1, 0, 0, 2, 0, 2]]
  | 7 => [[0, 0, 1, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0, 1, 0, 2]]
  | _ => [[0, 0, 1, 0, 0, 0, 0, 2]]

/-- The first `n` entries are zero and the later ones satisfy `0 ≤ b`. -/
@[expose] noncomputable def ovCovN : List ℤ → ℕ → Bool
  | [], _ => true
  | b :: bs, 0 => Int.ble' 0 b && ovCovN bs 0
  | b :: bs, n + 1 => Int.beq' 0 b && ovCovN bs n

/-- The first `n` entries are zero and the later ones satisfy `a ≤ 0`. -/
@[expose] noncomputable def ovCovP : List ℤ → ℕ → Bool
  | [], _ => true
  | a :: as, 0 => Int.ble' a 0 && ovCovP as 0
  | a :: as, n + 1 => Int.beq' a 0 && ovCovP as n

/-- The first `n` entries agree and the later ones are larger. -/
@[expose] noncomputable def ovCov : ℕ → List ℤ → List ℤ → Bool
  | n, [], bs => ovCovN bs n
  | n, a :: as, [] => ovCovP (a :: as) n
  | 0, a :: as, b :: bs => Int.ble' a b && ovCov 0 as bs
  | n + 1, a :: as, b :: bs => Int.beq' a b && ovCov n as bs

/-- Every vector of `P` is covered by a vector of `R`. -/
@[expose] noncomputable def ovAllCov (R P : List (List ℤ)) : Bool :=
  P.all fun e => ovForce e fun e => R.any fun e' => ovCov 3 e' e

private theorem dot_nil (l : List ℝ) : ovDot [] l = 0 := by cases l <;> rfl

private theorem covN_le : ∀ (b : List ℤ) (n : ℕ) (l : List ℝ), (∀ x ∈ l.drop n, x ≤ 0) →
    ovCovN b n = true → ovDot b l ≤ 0
  | [], _, l, _, _ => (dot_nil l).le
  | _ :: _, _, [], _, _ => le_rfl
  | b :: bs, 0, x :: l, h, hc => by
    simp only [ovCovN, Bool.and_eq_true, Int.ble'_eq_true] at hc
    have ih := covN_le bs 0 l (fun y hy => h y (by simpa using Or.inr hy)) hc.2
    have hx := h x (by simp)
    have hb : (0 : ℝ) ≤ b := by exact_mod_cast hc.1
    simp only [ovDot]
    nlinarith [mul_nonneg hb (neg_nonneg.2 hx)]
  | b :: bs, n + 1, x :: l, h, hc => by
    simp only [ovCovN, Bool.and_eq_true, Int.beq'_eq] at hc
    have ih := covN_le bs n l (fun y hy => h y (by simpa using hy)) hc.2
    simpa [ovDot, ← hc.1] using ih

private theorem covP_le : ∀ (a : List ℤ) (n : ℕ) (l : List ℝ), (∀ x ∈ l.drop n, x ≤ 0) →
    ovCovP a n = true → 0 ≤ ovDot a l
  | [], _, l, _, _ => (dot_nil l).ge
  | _ :: _, _, [], _, _ => le_rfl
  | b :: bs, 0, x :: l, h, hc => by
    simp only [ovCovP, Bool.and_eq_true, Int.ble'_eq_true] at hc
    have ih := covP_le bs 0 l (fun y hy => h y (by simpa using Or.inr hy)) hc.2
    have hx := h x (by simp)
    have hb : (b : ℝ) ≤ 0 := by exact_mod_cast hc.1
    simp only [ovDot]
    nlinarith [mul_nonneg (neg_nonneg.2 hb) (neg_nonneg.2 hx)]
  | b :: bs, n + 1, x :: l, h, hc => by
    simp only [ovCovP, Bool.and_eq_true, Int.beq'_eq] at hc
    have ih := covP_le bs n l (fun y hy => h y (by simpa using hy)) hc.2
    simpa [ovDot, hc.1] using ih

theorem ovCov_le : ∀ (n : ℕ) (a b : List ℤ) (l : List ℝ), (∀ x ∈ l.drop n, x ≤ 0) →
    ovCov n a b = true → ovDot b l ≤ ovDot a l
  | n, [], b, l, h, hc => (covN_le b n l h (by simpa [ovCov] using hc)).trans (dot_nil l).ge
  | n, a :: as, [], l, h, hc =>
    (dot_nil l).le.trans (covP_le (a :: as) n l h (by simpa [ovCov] using hc))
  | _, _ :: _, _ :: _, [], _, _ => le_rfl
  | 0, a :: as, b :: bs, x :: l, h, hc => by
    simp only [ovCov, Bool.and_eq_true, Int.ble'_eq_true] at hc
    have ih := ovCov_le 0 as bs l (fun y hy => h y (by simpa using Or.inr hy)) hc.2
    have hx := h x (by simp)
    have hb : (a : ℝ) ≤ b := by exact_mod_cast hc.1
    simp only [ovDot]
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (neg_nonneg.2 hx)]
  | n + 1, a :: as, b :: bs, x :: l, h, hc => by
    simp only [ovCov, Bool.and_eq_true, Int.beq'_eq] at hc
    have ih := ovCov_le n as bs l (fun y hy => h y (by simpa using hy)) hc.2
    simp only [ovDot, hc.1]
    linarith

section

variable {ι : Type*} {S : Set ι} {L : ι → List ℝ} {f g : ι → ℝ} {P Q R : List (List ℤ)}

theorem OvLe.cov (hL : ∀ i ∈ S, ∀ x ∈ (L i).drop 3, x ≤ 0) (h : OvLe S L f P)
    (hc : ovAllCov R P = true) : OvLe S L f R := by
  refine h.trans fun e he => ⟨1, zero_le_one, fun i hi => ?_⟩
  have hc' := List.all_eq_true.1 hc e he
  rw [ovForce_eq] at hc'
  obtain ⟨e', he', h1⟩ := List.any_eq_true.1 hc'
  rw [one_mul]
  exact (Real.exp_le_exp.2 (ovCov_le 3 e' e (L i) (hL i hi) h1)).trans (ovMon_le_sum he' _)

end

/-! ### The enumeration -/

/-- The bound for a product of powers of the covariances. -/
@[expose] def ovExpC (n₃ n₄ n₅ n₆ n₇ n₈ : ℕ) : List (List ℤ) :=
  ovMulPow (ovSz 3) n₃ (ovMulPow (ovSz 4) n₄ (ovMulPow (ovSz 5) n₅
    (ovMulPow (ovSz 6) n₆ (ovMulPow (ovSz 7) n₇ (ovMulPow (ovSz 8) n₈ [[]])))))

/-- The bound for the difference of the leading products at the two ends. -/
@[expose] def ovExpT (n₆ n₇ n₈ : ℕ) : List (List ℤ) :=
  (bif Nat.beq n₆ 0 then [] else ovProd (ovSzT 6) (ovExpC 0 0 0 (n₆ - 1) n₇ n₈)) ++
    ((bif Nat.beq n₇ 0 then [] else ovProd (ovSzT 7) (ovExpC 0 0 0 n₆ (n₇ - 1) n₈)) ++
      (bif Nat.beq n₈ 0 then [] else ovProd (ovSzT 8) (ovExpC 0 0 0 n₆ n₇ (n₈ - 1))))

/-- The bound for a product of powers of the means. -/
@[expose] def ovExpS (t : ℕ × ℕ × ℕ) : List (List ℤ) :=
  ovMulPow (ovSz 0) t.1 (ovMulPow (ovSz 1) t.2.1 (ovMulPow (ovSz 2) t.2.2 [[]]))

/-- All triples with sum `N`. -/
@[expose] def ovTri (N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (N + 1)).flatMap fun a => (List.range (N + 1 - a)).map fun b => (N - a - b, a, b)

/-- The powers of the means which are used, for the total degree `n` in the covariances; `na` says
that no covariance of `k₁` occurs. -/
@[expose] def ovSch (zl soft na : Bool) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  bif zl then
    let N := bif soft then 5 - 2 * n else 0
    bif na then (ovTri (Nat.max N 1)).filter fun t => Nat.ble 1 t.1 else ovTri N
  else [(0, 0, 0)]

/-- Whether the list `R` covers all admissible monomials. The limits `l₃`, `l₆`, `l₈` are those of
the three diagonal covariances. -/
@[expose] noncomputable def ovClsOk (l₃ l₆ l₈ : ℕ) (zl soft : Bool) (R : List (List ℤ)) : Bool :=
  (List.range (l₃ + 1)).all fun n₃ => (List.range (7 - n₃)).all fun n₄ =>
    (List.range (7 - n₃ - n₄)).all fun n₅ => (List.range (7 - n₃ - n₄ - n₅)).all fun n₆ =>
      (List.range (7 - n₃ - n₄ - n₅ - n₆)).all fun n₇ =>
        (List.range (7 - n₃ - n₄ - n₅ - n₆ - n₇)).all fun n₈ =>
          bif Nat.ble n₆ l₆ && Nat.ble n₈ l₈ then
            (ovSch zl soft (Nat.beq (n₃ + n₄ + n₅) 0) (n₃ + n₄ + n₅ + n₆ + n₇ + n₈)).all fun t =>
              ovAllCov R (ovProd (ovExpS t) (bif Nat.beq (n₆ + n₇ + n₈) 6 then ovExpT n₆ n₇ n₈
                else ovExpC n₃ n₄ n₅ n₆ n₇ n₈))
          else true

/-! ### Soundness -/

private theorem tri_mem {N a b c : ℕ} (h : a + b + c = N) : (a, b, c) ∈ ovTri N := by
  refine List.mem_flatMap.2 ⟨b, List.mem_range.2 (by omega), List.mem_map.2
    ⟨c, List.mem_range.2 (by omega), ?_⟩⟩
  rw [show N - b - c = a by omega]

/-- Enough powers of the means can be selected. -/
theorem ovSch_exists (zl soft : Bool) {n₀ n₁ n₂ a n : ℕ} (h1 : zl = true → 1 ≤ n₀ + a)
    (h2 : soft = true → 5 ≤ n₀ + n₁ + n₂ + 2 * n) :
    ∃ t ∈ ovSch zl soft (Nat.beq a 0) n, t.1 ≤ n₀ ∧ t.2.1 ≤ n₁ ∧ t.2.2 ≤ n₂ ∧
      (zl = false → t = (0, 0, 0)) ∧ (soft = false → t.2 = (0, 0)) := by
  cases zl with
  | false => exact ⟨(0, 0, 0), by simp [ovSch], by simp⟩
  | true =>
    have h1 := h1 rfl
    cases hb : Nat.beq a 0 with
    | true =>
      have ha : a = 0 := Nat.eq_of_beq_eq_true hb
      cases soft with
      | false =>
        exact ⟨(1, 0, 0), List.mem_filter.2 ⟨tri_mem rfl, rfl⟩, by simp only; omega, Nat.zero_le _,
          Nat.zero_le _, by simp, by simp⟩
      | true =>
        have h2 := h2 rfl
        have hN : ∃ N, N = max (5 - 2 * n) 1 := ⟨_, rfl⟩
        obtain ⟨N, hN⟩ := hN
        refine ⟨(min n₀ N, min n₁ (N - min n₀ N), N - min n₀ N - min n₁ (N - min n₀ N)), ?_,
          by simp only; omega, by simp only; omega, by simp only; omega, by simp, by simp⟩
        simp only [ovSch, Bool.cond_true]
        refine List.mem_filter.2 ⟨?_, Nat.ble_eq_true_of_le (by simp only; omega)⟩
        have : Nat.max (5 - 2 * n) 1 = N := hN.symm
        rw [this]
        exact tri_mem (by omega)
    | false =>
      cases soft with
      | false => exact ⟨(0, 0, 0), by simp [ovSch, ovTri], by simp⟩
      | true =>
        have h2 := h2 rfl
        have hN : ∃ N, N = 5 - 2 * n := ⟨_, rfl⟩
        obtain ⟨N, hN⟩ := hN
        refine ⟨(min n₀ N, min n₁ (N - min n₀ N), N - min n₀ N - min n₁ (N - min n₀ N)), ?_,
          by simp only; omega, by simp only; omega, by simp only; omega, by simp, by simp⟩
        simp only [ovSch, Bool.cond_true, Bool.cond_false, ← hN]
        exact tri_mem (by omega)

theorem ovClsOk_mem {l₃ l₆ l₈ : ℕ} {zl soft : Bool} {R : List (List ℤ)}
    (h : ovClsOk l₃ l₆ l₈ zl soft R = true) {n₃ n₄ n₅ n₆ n₇ n₈ : ℕ}
    (hd : n₃ + n₄ + n₅ + n₆ + n₇ + n₈ ≤ 6) (h₃ : n₃ ≤ l₃) (h₆ : n₆ ≤ l₆) (h₈ : n₈ ≤ l₈)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ ovSch zl soft (Nat.beq (n₃ + n₄ + n₅) 0)
      (n₃ + n₄ + n₅ + n₆ + n₇ + n₈)) :
    ovAllCov R (ovProd (ovExpS t) (bif Nat.beq (n₆ + n₇ + n₈) 6 then ovExpT n₆ n₇ n₈
      else ovExpC n₃ n₄ n₅ n₆ n₇ n₈)) = true := by
  have a₃ := List.all_eq_true.1 h n₃ (List.mem_range.2 (by omega))
  have a₄ := List.all_eq_true.1 a₃ n₄ (List.mem_range.2 (by omega))
  have a₅ := List.all_eq_true.1 a₄ n₅ (List.mem_range.2 (by omega))
  have a₆ := List.all_eq_true.1 a₅ n₆ (List.mem_range.2 (by omega))
  have a₇ := List.all_eq_true.1 a₆ n₇ (List.mem_range.2 (by omega))
  have a₈ := List.all_eq_true.1 a₇ n₈ (List.mem_range.2 (by omega))
  have e : (Nat.ble n₆ l₆ && Nat.ble n₈ l₈) = true := by
    rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq_true_of_le h₆, Nat.ble_eq_true_of_le h₈⟩
  rw [e, Bool.cond_true] at a₈
  exact List.all_eq_true.1 a₈ t ht

section

variable {ι : Type*} {S : Set ι} {L : ι → List ℝ}

/-- The sizes of the means and covariances. -/
structure OvSizes (S : Set ι) (L : ι → List ℝ) (zl soft : Bool) (v : ℕ → ι → ℝ) : Prop where
  neg : ∀ i ∈ S, ∀ x ∈ (L i).drop 3, x ≤ 0
  nonneg : ∀ k, ∀ i ∈ S, 0 ≤ v k i
  cov : ∀ k, 3 ≤ k → k ≤ 8 → OvLe S L (v k) (ovSz k)
  mean : ∃ K : ℝ, 1 ≤ K ∧ ∀ k, k ≤ 2 → ∀ i ∈ S, v k i ≤ K
  low : zl = true → OvLe S L (v 0) (ovSz 0)
  soft : soft = true → OvLe S L (v 1) (ovSz 1) ∧ OvLe S L (v 2) (ovSz 2)

variable {zl soft : Bool} {v : ℕ → ι → ℝ}

/-- The powers of the means which are not used are bounded. -/
theorem OvSizes.means (H : OvSizes S L zl soft v) {n₀ n₁ n₂ : ℕ} {t : ℕ × ℕ × ℕ} (h₀ : t.1 ≤ n₀)
    (h₁ : t.2.1 ≤ n₁) (h₂ : t.2.2 ≤ n₂) (hz : zl = false → t = (0, 0, 0))
    (hs : soft = false → t.2 = (0, 0)) :
    OvLe S L (fun i => v 0 i ^ n₀ * (v 1 i ^ n₁ * v 2 i ^ n₂)) (ovExpS t) := by
  obtain ⟨K, hK, b⟩ := H.mean
  have K0 : 0 ≤ K := zero_le_one.trans hK
  have key : OvLe S L (fun i => v 0 i ^ t.1 * (v 1 i ^ t.2.1 * (v 2 i ^ t.2.2 * 1)))
      (ovExpS t) := by
    have one : OvLe S L (fun _ => (1 : ℝ)) [[]] := OvLe.of_const zero_le_one fun _ _ => le_rfl
    have o0 : ∀ i ∈ S, (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
    have p : ∀ k n, ∀ i ∈ S, 0 ≤ v k i ^ n := fun k n i hi => pow_nonneg (H.nonneg k i hi) n
    cases zl with
    | false => rw [hz rfl]; simpa [ovExpS, ovMulPow] using one
    | true =>
      have l0 := H.low rfl
      cases soft with
      | false =>
        obtain ⟨t0, t1, t2⟩ := t
        have := hs rfl
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        have := l0.mulPow (H.nonneg 0) one o0 t0
        simpa [ovExpS, ovMulPow] using this
      | true =>
        obtain ⟨l1, l2⟩ := H.soft rfl
        have a2 := l2.mulPow (H.nonneg 2) one o0 t.2.2
        have a1 := l1.mulPow (H.nonneg 1) a2 (fun i hi => by simpa using p 2 _ i hi) t.2.1
        exact l0.mulPow (H.nonneg 0) a1 (fun i hi =>
          mul_nonneg (p 1 _ i hi) (by simpa using p 2 _ i hi)) t.1
  refine key.const_mul (K := K ^ (n₀ - t.1) * (K ^ (n₁ - t.2.1) * K ^ (n₂ - t.2.2)))
    (by positivity) fun i hi => ?_
  have q : ∀ k, k ≤ 2 → ∀ n m, m ≤ n → v k i ^ n ≤ K ^ (n - m) * v k i ^ m := fun k hk n m hm => by
    calc v k i ^ n = v k i ^ (n - m) * v k i ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (H.nonneg k i hi) (b k hk i hi) _)
          (pow_nonneg (H.nonneg k i hi) _)
  have q0 := q 0 (by norm_num) n₀ _ h₀
  have q1 := q 1 (by norm_num) n₁ _ h₁
  have q2 := q 2 le_rfl n₂ _ h₂
  have w : ∀ k n, 0 ≤ v k i ^ n := fun k n => pow_nonneg (H.nonneg k i hi) n
  have w0 := w 0 t.1; have w1 := w 1 t.2.1; have w2 := w 2 t.2.2
  calc _ ≤ (K ^ (n₀ - t.1) * v 0 i ^ t.1) * ((K ^ (n₁ - t.2.1) * v 1 i ^ t.2.1) *
        (K ^ (n₂ - t.2.2) * v 2 i ^ t.2.2)) :=
        mul_le_mul q0 (mul_le_mul q1 q2 (w 2 n₂) (by positivity))
          (mul_nonneg (w 1 n₁) (w 2 n₂)) (by positivity)
    _ = _ := by ring

theorem OvSizes.covs (H : OvSizes S L zl soft v) (n₃ n₄ n₅ n₆ n₇ n₈ : ℕ) :
    OvLe S L (fun i => v 3 i ^ n₃ * (v 4 i ^ n₄ * (v 5 i ^ n₅ * (v 6 i ^ n₆ * (v 7 i ^ n₇ *
      (v 8 i ^ n₈ * 1)))))) (ovExpC n₃ n₄ n₅ n₆ n₇ n₈) := by
  have one : OvLe S L (fun _ => (1 : ℝ)) [[]] := OvLe.of_const zero_le_one fun _ _ => le_rfl
  have o0 : ∀ i ∈ S, (0 : ℝ) ≤ 1 := fun _ _ => zero_le_one
  have p : ∀ k n, ∀ i ∈ S, 0 ≤ v k i ^ n := fun k n i hi => pow_nonneg (H.nonneg k i hi) n
  have p8 : ∀ i ∈ S, 0 ≤ v 8 i ^ n₈ * 1 := fun i hi => mul_nonneg (p 8 _ i hi) zero_le_one
  have p7 : ∀ i ∈ S, 0 ≤ v 7 i ^ n₇ * (v 8 i ^ n₈ * 1) := fun i hi =>
    mul_nonneg (p 7 _ i hi) (p8 i hi)
  have p6 : ∀ i ∈ S, 0 ≤ v 6 i ^ n₆ * (v 7 i ^ n₇ * (v 8 i ^ n₈ * 1)) := fun i hi =>
    mul_nonneg (p 6 _ i hi) (p7 i hi)
  have p5 : ∀ i ∈ S, 0 ≤ v 5 i ^ n₅ * (v 6 i ^ n₆ * (v 7 i ^ n₇ * (v 8 i ^ n₈ * 1))) :=
    fun i hi => mul_nonneg (p 5 _ i hi) (p6 i hi)
  have p4 : ∀ i ∈ S, 0 ≤ v 4 i ^ n₄ * (v 5 i ^ n₅ * (v 6 i ^ n₆ * (v 7 i ^ n₇ *
      (v 8 i ^ n₈ * 1)))) := fun i hi => mul_nonneg (p 4 _ i hi) (p5 i hi)
  have c8 := (H.cov 8 (by norm_num) le_rfl).mulPow (H.nonneg 8) one o0 n₈
  have c7 := (H.cov 7 (by norm_num) (by norm_num)).mulPow (H.nonneg 7) c8 p8 n₇
  have c6 := (H.cov 6 (by norm_num) (by norm_num)).mulPow (H.nonneg 6) c7 p7 n₆
  have c5 := (H.cov 5 (by norm_num) (by norm_num)).mulPow (H.nonneg 5) c6 p6 n₅
  have c4 := (H.cov 4 (by norm_num) (by norm_num)).mulPow (H.nonneg 4) c5 p5 n₄
  exact (H.cov 3 le_rfl (by norm_num)).mulPow (H.nonneg 3) c4 p4 n₃

/-- **Admissible monomials without a leading part are bounded by the class.** -/
theorem OvSizes.low_bound (H : OvSizes S L zl soft v) {l₃ l₆ l₈ : ℕ} {R : List (List ℤ)}
    (h : ovClsOk l₃ l₆ l₈ zl soft R = true) {n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ : ℕ}
    (hd : n₃ + n₄ + n₅ + n₆ + n₇ + n₈ ≤ 6) (h₃ : n₃ ≤ l₃) (h₆ : n₆ ≤ l₆) (h₈ : n₈ ≤ l₈)
    (hP : n₆ + n₇ + n₈ ≤ 5) (h1 : zl = true → 1 ≤ n₀ + (n₃ + n₄ + n₅))
    (h2 : soft = true → 5 ≤ n₀ + n₁ + n₂ + 2 * (n₃ + n₄ + n₅ + n₆ + n₇ + n₈)) :
    OvLe S L (fun i => v 0 i ^ n₀ * (v 1 i ^ n₁ * v 2 i ^ n₂) * (v 3 i ^ n₃ * (v 4 i ^ n₄ *
      (v 5 i ^ n₅ * (v 6 i ^ n₆ * (v 7 i ^ n₇ * (v 8 i ^ n₈ * 1))))))) R := by
  obtain ⟨t, ht, t0, t1, t2, tz, ts⟩ := ovSch_exists zl soft h1 h2
  have ok := ovClsOk_mem h hd h₃ h₆ h₈ ht
  have e : Nat.beq (n₆ + n₇ + n₈) 6 = false :=
    Bool.eq_false_iff.2 fun h' => by have := Nat.eq_of_beq_eq_true h'; omega
  rw [e, Bool.cond_false] at ok
  refine ((H.means t0 t1 t2 tz ts).mul (H.covs n₃ n₄ n₅ n₆ n₇ n₈) fun i hi => ?_).cov H.neg ok
  have p : ∀ k n, 0 ≤ v k i ^ n := fun k n => pow_nonneg (H.nonneg k i hi) n
  have := p 3 n₃; have := p 4 n₄; have := p 5 n₅; have := p 6 n₆; have := p 7 n₇; have := p 8 n₈
  positivity

private theorem pow_diff {x y X d : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ X) (hd : |x - y| ≤ d) (n : ℕ) :
    |x ^ n - y ^ n| ≤ if n = 0 then 0 else n * (d * X ^ (n - 1)) := by
  have X0 : 0 ≤ X := (abs_nonneg x).trans hx
  have d0 : 0 ≤ d := (abs_nonneg _).trans hd
  rcases n with _ | n
  · simp
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) = x * (x ^ (n + 1) - y ^ (n + 1)) +
      (x - y) * y ^ (n + 1) := by ring
    have h1 : |x * (x ^ (n + 1) - y ^ (n + 1))| ≤ X * (((n + 1 : ℕ) : ℝ) * (d * X ^ n)) := by
      rw [abs_mul]; exact mul_le_mul hx ih (abs_nonneg _) X0
    have h2 : |(x - y) * y ^ (n + 1)| ≤ d * X ^ (n + 1) := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul hd (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity) d0
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast; ring

private theorem prod_diff {x y z x' y' z' X Y Z a b c : ℝ} (hx : |x| ≤ X) (hx' : |x'| ≤ X)
    (hy : |y| ≤ Y) (hy' : |y'| ≤ Y) (hz : |z| ≤ Z) (hz' : |z'| ≤ Z) (ha : |x - x'| ≤ a)
    (hb : |y - y'| ≤ b) (hc : |z - z'| ≤ c) (l m n : ℕ) :
    |x ^ l * y ^ m * z ^ n - x' ^ l * y' ^ m * z' ^ n| ≤
      (if l = 0 then 0 else l * (a * X ^ (l - 1))) * (Y ^ m * Z ^ n) +
        ((if m = 0 then 0 else m * (b * Y ^ (m - 1))) * (X ^ l * Z ^ n) +
          (if n = 0 then 0 else n * (c * Z ^ (n - 1))) * (X ^ l * Y ^ m)) := by
  have X0 : 0 ≤ X := (abs_nonneg x).trans hx
  have Y0 : 0 ≤ Y := (abs_nonneg y).trans hy
  have Z0 : 0 ≤ Z := (abs_nonneg z).trans hz
  have p : ∀ {u U : ℝ} (k : ℕ), |u| ≤ U → |u ^ k| ≤ U ^ k := fun k h => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h _
  have e : x ^ l * y ^ m * z ^ n - x' ^ l * y' ^ m * z' ^ n = (x ^ l - x' ^ l) * (y ^ m * z ^ n) +
      ((y ^ m - y' ^ m) * (x' ^ l * z ^ n) + (z ^ n - z' ^ n) * (x' ^ l * y' ^ m)) := by ring
  have h1 := pow_diff hx hx' ha l
  have h2 := pow_diff hy hy' hb m
  have h3 := pow_diff hz hz' hc n
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul, abs_mul]
    exact mul_le_mul h1 (mul_le_mul (p m hy) (p n hz) (abs_nonneg _) (by positivity))
      (by positivity) ((abs_nonneg _).trans h1)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul h2 (mul_le_mul (p l hx') (p n hz) (abs_nonneg _) (by positivity))
      (by positivity) ((abs_nonneg _).trans h2)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul h3 (mul_le_mul (p l hx') (p m hy') (abs_nonneg _) (by positivity))
      (by positivity) ((abs_nonneg _).trans h3)

/-- **The change of a leading monomial between the two ends is bounded by the class.** -/
theorem OvSizes.top_bound (H : OvSizes S L zl soft v) {l₃ l₆ l₈ : ℕ} {R : List (List ℤ)}
    (h : ovClsOk l₃ l₆ l₈ zl soft R = true) {n₀ n₁ n₂ n₆ n₇ n₈ : ℕ} (hP : n₆ + n₇ + n₈ = 6)
    (h₆ : n₆ ≤ l₆) (h₈ : n₈ ≤ l₈) (h1 : zl = true → 1 ≤ n₀) {c c' r : ℕ → ι → ℝ}
    (hc : ∀ k, ∀ i ∈ S, |c k i| ≤ v k i) (hc' : ∀ k, ∀ i ∈ S, |c' k i| ≤ v k i)
    (hr : ∀ k, ∀ i ∈ S, |c k i - c' k i| ≤ r k i)
    (hd : ∀ k, 6 ≤ k → k ≤ 8 → OvLe S L (r k) (ovSzT k)) :
    OvLe S L (fun i => v 0 i ^ n₀ * (v 1 i ^ n₁ * v 2 i ^ n₂) *
      |c 6 i ^ n₆ * c 7 i ^ n₇ * c 8 i ^ n₈ - c' 6 i ^ n₆ * c' 7 i ^ n₇ * c' 8 i ^ n₈|) R := by
  obtain ⟨t, ht, t0, t1, t2, tz, ts⟩ := ovSch_exists (n₀ := n₀) (n₁ := n₁) (n₂ := n₂)
    (a := 0 + 0 + 0) (n := 0 + 0 + 0 + n₆ + n₇ + n₈) zl soft (by simpa using h1)
    (fun _ => by omega)
  have ok := ovClsOk_mem h (by omega) (Nat.zero_le _) h₆ h₈ ht
  have e : Nat.beq (n₆ + n₇ + n₈) 6 = true := by rw [hP]; rfl
  rw [e, Bool.cond_true] at ok
  refine OvLe.cov H.neg ((H.means t0 t1 t2 tz ts).mul ?_ fun i hi => abs_nonneg _) ok
  have p : ∀ k n, ∀ i ∈ S, 0 ≤ v k i ^ n := fun k n i hi => pow_nonneg (H.nonneg k i hi) n
  have sub : ∀ {P Q : List (List ℤ)} {f : ι → ℝ}, OvLe S L f P → (∀ e ∈ P, e ∈ Q) →
      OvLe S L f Q := fun hf hPQ => hf.trans fun e he => ⟨1, zero_le_one, fun i _ => by
    rw [one_mul]; exact ovMon_le_sum (hPQ e he) _⟩
  have r0 : ∀ k, ∀ i ∈ S, 0 ≤ r k i := fun k i hi => (abs_nonneg _).trans (hr k i hi)
  have b6 : OvLe S L (fun i => (if n₆ = 0 then 0 else n₆ * (r 6 i * v 6 i ^ (n₆ - 1))) *
      (v 7 i ^ n₇ * v 8 i ^ n₈)) (ovExpT n₆ n₇ n₈) := by
    by_cases h0 : n₆ = 0
    · simpa [h0] using OvLe.zero
    have hb : Nat.beq n₆ 0 = false :=
      Bool.eq_false_iff.2 fun h' => h0 (Nat.eq_of_beq_eq_true h')
    refine sub (((hd 6 le_rfl (by norm_num)).mul (H.covs 0 0 0 (n₆ - 1) n₇ n₈) fun i hi => ?_)
      |>.const_mul (K := n₆) n₆.cast_nonneg fun i _ => le_of_eq ?_) fun e he => ?_
    · have := p 6 (n₆ - 1) i hi; have := p 7 n₇ i hi; have := p 8 n₈ i hi; positivity
    · simp only [h0, ite_false]; ring
    · exact List.mem_append_left _ (by rw [hb]; exact he)
  have b7 : OvLe S L (fun i => (if n₇ = 0 then 0 else n₇ * (r 7 i * v 7 i ^ (n₇ - 1))) *
      (v 6 i ^ n₆ * v 8 i ^ n₈)) (ovExpT n₆ n₇ n₈) := by
    by_cases h0 : n₇ = 0
    · simpa [h0] using OvLe.zero
    have hb : Nat.beq n₇ 0 = false :=
      Bool.eq_false_iff.2 fun h' => h0 (Nat.eq_of_beq_eq_true h')
    refine sub (((hd 7 (by norm_num) (by norm_num)).mul (H.covs 0 0 0 n₆ (n₇ - 1) n₈)
      fun i hi => ?_) |>.const_mul (K := n₇) n₇.cast_nonneg fun i _ => le_of_eq ?_) fun e he => ?_
    · have := p 6 n₆ i hi; have := p 7 (n₇ - 1) i hi; have := p 8 n₈ i hi; positivity
    · simp only [h0, ite_false]; ring
    · exact List.mem_append_right _ (List.mem_append_left _ (by rw [hb]; exact he))
  have b8 : OvLe S L (fun i => (if n₈ = 0 then 0 else n₈ * (r 8 i * v 8 i ^ (n₈ - 1))) *
      (v 6 i ^ n₆ * v 7 i ^ n₇)) (ovExpT n₆ n₇ n₈) := by
    by_cases h0 : n₈ = 0
    · simpa [h0] using OvLe.zero
    have hb : Nat.beq n₈ 0 = false :=
      Bool.eq_false_iff.2 fun h' => h0 (Nat.eq_of_beq_eq_true h')
    refine sub (((hd 8 (by norm_num) le_rfl).mul (H.covs 0 0 0 n₆ n₇ (n₈ - 1))
      fun i hi => ?_) |>.const_mul (K := n₈) n₈.cast_nonneg fun i _ => le_of_eq ?_) fun e he => ?_
    · have := p 6 n₆ i hi; have := p 7 n₇ i hi; have := p 8 (n₈ - 1) i hi; positivity
    · simp only [h0, ite_false]; ring
    · exact List.mem_append_right _ (List.mem_append_right _ (by rw [hb]; exact he))
  exact (b6.add (b7.add b8)).mono fun i hi => prod_diff (hc 6 i hi) (hc' 6 i hi) (hc 7 i hi)
    (hc' 7 i hi) (hc 8 i hi) (hc' 8 i hi) (hr 6 i hi) (hr 7 i hi) (hr 8 i hi) n₆ n₇ n₈

end

/-! ### The leading monomials -/

/-- The sizes of `c₂₂, c₂₃, c₃₃` for the inner blocks alone. -/
@[expose] def ovSz₀ : ℕ → List (List ℤ)
  | 6 => [[1], [0, 1, 0, 0, 0, 2]]
  | 7 => [[0, 1, 0, 0, 0, 1]]
  | _ => [[0, 1]]

/-- Whether `R` covers the leading monomials with the limits `l₆`, `l₈`. -/
@[expose] noncomputable def ovLeadOk (l₆ l₈ : ℕ) (R : List (List ℤ)) : Bool :=
  (ovTri 6).all fun t => bif Nat.ble t.1 l₆ && Nat.ble t.2.2 l₈ then
    ovAllCov R (ovMulPow (ovSz₀ 6) t.1 (ovMulPow (ovSz₀ 7) t.2.1 (ovMulPow (ovSz₀ 8) t.2.2 [[]])))
      else true

/-- **The leading monomials are bounded by the list.** -/
theorem ovLead_bound {ι : Type*} {S : Set ι} {L : ι → List ℝ} {l₆ l₈ : ℕ} {R : List (List ℤ)}
    (h : ovLeadOk l₆ l₈ R = true) (hL : ∀ i ∈ S, ∀ x ∈ (L i).drop 3, x ≤ 0) {v : ℕ → ι → ℝ}
    (h0 : ∀ k, ∀ i ∈ S, 0 ≤ v k i) (hv : ∀ k, 6 ≤ k → k ≤ 8 → OvLe S L (v k) (ovSz₀ k))
    {n₆ n₇ n₈ : ℕ} (hP : n₆ + n₇ + n₈ = 6) (h₆ : n₆ ≤ l₆) (h₈ : n₈ ≤ l₈) :
    OvLe S L (fun i => v 6 i ^ n₆ * (v 7 i ^ n₇ * (v 8 i ^ n₈ * 1))) R := by
  have one : OvLe S L (fun _ => (1 : ℝ)) [[]] := OvLe.of_const zero_le_one fun _ _ => le_rfl
  have p : ∀ k n, ∀ i ∈ S, 0 ≤ v k i ^ n := fun k n i hi => pow_nonneg (h0 k i hi) n
  have p8 : ∀ i ∈ S, 0 ≤ v 8 i ^ n₈ * 1 := fun i hi => mul_nonneg (p 8 _ i hi) zero_le_one
  have c8 := (hv 8 (by norm_num) le_rfl).mulPow (h0 8) one (fun _ _ => zero_le_one) n₈
  have c7 := (hv 7 (by norm_num) (by norm_num)).mulPow (h0 7) c8 p8 n₇
  have c6 := (hv 6 le_rfl (by norm_num)).mulPow (h0 6) c7
    (fun i hi => mul_nonneg (p 7 _ i hi) (p8 i hi)) n₆
  have ok := List.all_eq_true.1 h _ (tri_mem hP)
  have e : (Nat.ble n₆ l₆ && Nat.ble n₈ l₈) = true := by
    rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq_true_of_le h₆, Nat.ble_eq_true_of_le h₈⟩
  simp only [e, Bool.cond_true] at ok
  exact c6.cov hL ok

end QED.ThreeLoopE.SetEOv
