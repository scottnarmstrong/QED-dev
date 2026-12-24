/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cSharpDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The block `P` of f3c in the variables of the change of damping

With `x = α₅ + α₆`, `p = α₁ + α₄`, `q = α₂ + α₇` one has `U_P = x (p + q) + p q`, and the leading
coefficient `cG` depends on `x, p, q` only. After cancellations, exact in the dimension, it has the
monomials `x ^ i p ^ j q ^ k` with `i ≤ 3` and `j, k ≤ 4` (`cHTable`). This makes the weight of the
block integrable in all directions except its scale: `cShp_weight_le`. The two dampings are compared
with the scale in `cShp_exponents`.
-/

public section

namespace QED.ThreeLoopE.SetEF3c

open QED.Algebra.IBPCert

/-- The leading coefficient in the variables `x, p, q`: `(i, j, k, c)` stands for the term
`c(d) x ^ i p ^ j q ^ k`. -/
private def cHTable : List (ℕ × ℕ × ℕ × List ℤ) := [
  (3, 3, 0, [128, -128, -56, 36, 6, -1]), (3, 2, 1, [384, -384, -168, 108, 18, -3]),
  (3, 1, 2, [384, -384, -168, 108, 18, -3]), (3, 0, 3, [128, -128, -56, 36, 6, -1]),
  (2, 4, 0, [0, -144, 24, 56, 2, -1]), (2, 3, 1, [768, -416, -520, 160, 30, -4]),
  (2, 2, 2, [1536, -544, -1088, 208, 56, -6]), (2, 1, 3, [768, -416, -520, 160, 30, -4]),
  (2, 0, 4, [0, -144, 24, 56, 2, -1]), (1, 4, 1, [768, -448, -336, 68, 12, -1]),
  (1, 3, 2, [-384, 736, -656, 100, 36, -3]), (1, 2, 3, [-384, 736, -656, 100, 36, -3]),
  (1, 1, 4, [768, -448, -336, 68, 12, -1]), (0, 4, 2, [768, -304, -360, 12, 10]),
  (0, 3, 3, [2048, -1152, -640, 24, 20]), (0, 2, 4, [768, -304, -360, 12, 10])]

private theorem cG_eq (d x p q : ℂ) : cG d (x + q) (-x) (x + p) =
    (cHTable.map fun r => Poly.eval d r.2.2.2 * (x ^ r.1 * p ^ r.2.1 * q ^ r.2.2.1)).sum := by
  simp only [cG, cGTable, cHTable, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Poly.eval_cons, Poly.eval_nil]
  push_cast
  ring

private theorem polyEval_bound : ∀ c : Poly, ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ 5 →
    ‖Poly.eval d c‖ ≤ C
  | [] => ⟨0, le_rfl, fun d _ => by simp⟩
  | a :: c => by
    obtain ⟨C, hC, b⟩ := polyEval_bound c
    refine ⟨‖(a : ℂ)‖ + 5 * C, by positivity, fun d hd => ?_⟩
    rw [Poly.eval_cons]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    gcongr
    exact b d hd

section Pos

variable {x p q : ℝ}

/-- A monomial of degree `16` with exponents at most `8` is a product of eight terms of `U`. -/
private theorem mono_le (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) {a b c : ℕ} (ha : a ≤ 8)
    (hb : b ≤ 8) (hc : c ≤ 8) (h : a + b + c = 16) :
    x ^ a * p ^ b * q ^ c ≤ (x * (p + q) + p * q) ^ 8 := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le ha
  obtain rfl : a = u + v := by omega
  obtain rfl : b = u + w := by omega
  obtain rfl : c = v + w := by omega
  have e : u + v + w = 8 := by omega
  have h1 : x * p ≤ x * (p + q) + p * q := by nlinarith [mul_pos hx hq, mul_pos hp hq]
  have h2 : x * q ≤ x * (p + q) + p * q := by nlinarith [mul_pos hx hp, mul_pos hp hq]
  have h3 : p * q ≤ x * (p + q) + p * q := by nlinarith [mul_pos hx hp, mul_pos hx hq]
  calc x ^ (u + v) * p ^ (u + w) * q ^ (v + w) = (x * p) ^ u * (x * q) ^ v * (p * q) ^ w := by ring
    _ ≤ (x * (p + q) + p * q) ^ u * (x * (p + q) + p * q) ^ v * (x * (p + q) + p * q) ^ w := by
        gcongr
    _ = _ := by rw [← pow_add, ← pow_add, e]

/-- The bounds of the weight `w` of the block by each of the three variables. -/
private def Bd (C x p q w : ℝ) : Prop :=
  x ^ 4 * p ^ 3 * q ^ 3 * w * (x + p + q) ≤ C * x * (x * (p + q) + p * q) ^ 8 ∧
  x ^ 4 * p ^ 3 * q ^ 3 * w * (x + p + q) ≤ C * p * (x * (p + q) + p * q) ^ 8 ∧
  x ^ 4 * p ^ 3 * q ^ 3 * w * (x + p + q) ≤ C * q * (x * (p + q) + p * q) ^ 8

private theorem row_le (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) {i j k : ℕ} (hi : i ≤ 3)
    (hj : j ≤ 4) (hk : k ≤ 4) (h : i + j + k = 6) : Bd 3 x p q (x ^ i * p ^ j * q ^ k) := by
  have M : ∀ {a b c : ℕ}, a ≤ 8 → b ≤ 8 → c ≤ 8 → a + b + c = 16 →
    x ^ a * p ^ b * q ^ c ≤ (x * (p + q) + p * q) ^ 8 := mono_le hx hp hq
  refine ⟨?_, ?_, ?_⟩
  · have h1 := M (a := 4 + i) (b := 3 + j) (c := 3 + k) (by omega) (by omega) (by omega) (by omega)
    have h2 := M (a := 3 + i) (b := 4 + j) (c := 3 + k) (by omega) (by omega) (by omega) (by omega)
    have h3 := M (a := 3 + i) (b := 3 + j) (c := 4 + k) (by omega) (by omega) (by omega) (by omega)
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hx.le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
  · have h1 := M (a := 5 + i) (b := 2 + j) (c := 3 + k) (by omega) (by omega) (by omega) (by omega)
    have h2 := M (a := 4 + i) (b := 3 + j) (c := 3 + k) (by omega) (by omega) (by omega) (by omega)
    have h3 := M (a := 4 + i) (b := 2 + j) (c := 4 + k) (by omega) (by omega) (by omega) (by omega)
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hp.le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring
  · have h1 := M (a := 5 + i) (b := 3 + j) (c := 2 + k) (by omega) (by omega) (by omega) (by omega)
    have h2 := M (a := 4 + i) (b := 4 + j) (c := 2 + k) (by omega) (by omega) (by omega) (by omega)
    have h3 := M (a := 4 + i) (b := 3 + j) (c := 3 + k) (by omega) (by omega) (by omega) (by omega)
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hq.le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

private theorem Bd.step {C D c w v n : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (h : Bd C x p q w)
    (h' : Bd D x p q v) (hc : 0 ≤ c) (hn : n ≤ c * w + v) : Bd (c * C + D) x p q n := by
  have m : x ^ 4 * p ^ 3 * q ^ 3 * n * (x + p + q) ≤
      c * (x ^ 4 * p ^ 3 * q ^ 3 * w * (x + p + q)) + x ^ 4 * p ^ 3 * q ^ 3 * v * (x + p + q) := by
    calc _ ≤ x ^ 4 * p ^ 3 * q ^ 3 * (c * w + v) * (x + p + q) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · refine (m.trans (add_le_add (mul_le_mul_of_nonneg_left h.1 hc) h'.1)).trans_eq ?_; ring
  · refine (m.trans (add_le_add (mul_le_mul_of_nonneg_left h.2.1 hc) h'.2.1)).trans_eq ?_; ring
  · refine (m.trans (add_le_add (mul_le_mul_of_nonneg_left h.2.2 hc) h'.2.2)).trans_eq ?_; ring

private theorem list_le : ∀ L : List (ℕ × ℕ × ℕ × List ℤ),
    (∀ r ∈ L, r.1 ≤ 3 ∧ r.2.1 ≤ 4 ∧ r.2.2.1 ≤ 4 ∧ r.1 + r.2.1 + r.2.2.1 = 6) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ 5 → ∀ x p q : ℝ, 0 < x → 0 < p → 0 < q →
      Bd C x p q ‖(L.map fun r => Poly.eval d r.2.2.2 *
        ((x : ℂ) ^ r.1 * (p : ℂ) ^ r.2.1 * (q : ℂ) ^ r.2.2.1)).sum‖
  | [], _ => ⟨0, le_rfl, fun d _ x p q _ _ _ => by simp [Bd]⟩
  | r :: L, h => by
    obtain ⟨C, hC, b⟩ := list_le L fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨c, hc, b'⟩ := polyEval_bound r.2.2.2
    obtain ⟨h1, h2, h3, h4⟩ := h r List.mem_cons_self
    refine ⟨c * 3 + C, by positivity, fun d hd x p q hx hp hq =>
      (row_le hx hp hq h1 h2 h3 h4).step hx hp hq (b d hd x p q hx hp hq) hc ?_⟩
    rw [List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
      abs_of_pos hp, abs_of_pos hq]
    gcongr
    exact b' d hd

/-- The leading coefficient, with its weight, is small when one of `x, p, q` is. -/
private theorem cG_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ 5 → ∀ x p q : ℝ, 0 < x → 0 < p → 0 < q →
    Bd C x p q ‖cG d ((x : ℂ) + q) (-x) (x + p)‖ := by
  obtain ⟨C, hC, b⟩ := list_le cHTable (by decide)
  exact ⟨C, hC, fun d hd x p q hx hp hq => by rw [cG_eq]; exact b d hd x p q hx hp hq⟩

end Pos

/-! ### The block in the parameters -/

/-- The sum of the parameters of the block `P`. -/
@[expose] noncomputable def cShpN (α : Fin 8 → ℝ) : ℝ := α 1 + α 2 + α 4 + α 5 + α 6 + α 7

/-- The product of the ratios of the parameters of the block `P` to their sum. -/
@[expose] noncomputable def cShpR (α : Fin 8 → ℝ) : ℝ :=
  α 1 / cShpN α * (α 2 / cShpN α) * (α 4 / cShpN α) * (α 5 / cShpN α) * (α 6 / cShpN α) *
    (α 7 / cShpN α)

variable {α : Fin 8 → ℝ}

theorem cShpN_pos (h : ∀ i, 0 < α i) : 0 < cShpN α := by
  have := h 1; have := h 2; have := h 4; have := h 5; have := h 6; have := h 7
  unfold cShpN; positivity

theorem cShpR_pos (h : ∀ i, 0 < α i) : 0 < cShpR α := by
  have := h 1; have := h 2; have := h 4; have := h 5; have := h 6; have := h 7
  have := cShpN_pos h
  unfold cShpR; positivity

private theorem one_mul_one {a b : ℝ} (ha : a ≤ 1) (h0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left h0 ha).trans hb

private theorem cUP_xpq (α : Fin 8 → ℝ) : cUP α =
    (α 5 + α 6) * ((α 1 + α 4) + (α 2 + α 7)) + (α 1 + α 4) * (α 2 + α 7) := by
  unfold cUP; ring

/-- **The weight of the block** is integrable in every direction except the scale. -/
theorem cShp_weight_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℂ, ‖d‖ ≤ 5 → ∀ α : Fin 8 → ℝ, (∀ i, 0 < α i) →
    α 1 * α 2 * (α 4 * α 5 * α 6 * α 7) ^ 2 * ‖cG d (cP22 α) (cP23 α) (cP33 α)‖ ≤
      C * (cUP α ^ 2 * cShpR α ^ (1 / 6 : ℝ)) := by
  obtain ⟨C, hC, b⟩ := cG_bd
  refine ⟨C, hC, fun d hd α h => ?_⟩
  have h1 := h 1; have h2 := h 2; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have hU := cUP_pos h
  have hN := cShpN_pos h
  have hR := cShpR_pos h
  obtain ⟨x, ex⟩ : ∃ x, x = α 5 + α 6 := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p, p = α 1 + α 4 := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = α 2 + α 7 := ⟨_, rfl⟩
  have hx : 0 < x := by rw [ex]; positivity
  have hp : 0 < p := by rw [ep]; positivity
  have hq : 0 < q := by rw [eq]; positivity
  obtain ⟨b1, b2, b3⟩ := b d hd x p q hx hp hq
  have eU : x * (p + q) + p * q = cUP α := by rw [cUP_xpq, ex, ep, eq]
  have eN : x + p + q = cShpN α := by rw [ex, ep, eq, cShpN]; ring
  rw [eU, eN] at b1 b2 b3
  -- the leading coefficient in the variables of the block
  have eG : ‖cG d (cP22 α) (cP23 α) (cP33 α)‖ =
      ‖cG d ((x : ℂ) + q) (-x) (x + p)‖ / (64 * cUP α ^ 6) := by
    have e1 : (cP22 α : ℂ) = ((1 / (2 * cUP α) : ℝ) : ℂ) * ((x : ℂ) + q) := by
      rw [cP22, ex, eq]; push_cast; ring
    have e2 : (cP23 α : ℂ) = ((1 / (2 * cUP α) : ℝ) : ℂ) * (-x) := by
      rw [cP23, ex]; push_cast; ring
    have e3 : (cP33 α : ℂ) = ((1 / (2 * cUP α) : ℝ) : ℂ) * ((x : ℂ) + p) := by
      rw [cP33, ex, ep]; push_cast; ring
    rw [e1, e2, e3, cG_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp; ring
  obtain ⟨w, hw⟩ : ∃ w, w = ‖cG d ((x : ℂ) + q) (-x) (x + p)‖ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; exact norm_nonneg _
  rw [← hw] at b1 b2 b3 eG
  obtain ⟨L, hL⟩ : ∃ L, L = x ^ 4 * p ^ 3 * q ^ 3 * w / cUP α ^ 8 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hLt : ∀ t, x ^ 4 * p ^ 3 * q ^ 3 * w * cShpN α ≤ C * t * cUP α ^ 8 →
      L * cShpN α ≤ C * t := fun t ht => by
    rw [hL, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact ht
  have c1 := hLt x b1; have c2 := hLt p b2; have c3 := hLt q b3
  -- the fractions inside the three sums
  obtain ⟨f, hf⟩ : ∃ f, f = α 1 * α 2 * (α 4 * α 5 * α 6 * α 7) ^ 2 / (x ^ 4 * p ^ 3 * q ^ 3) :=
    ⟨_, rfl⟩
  have hf0 : 0 < f := by rw [hf]; positivity
  have r : ∀ {a t : ℝ}, 0 < a → a ≤ t → a / t ≤ 1 := fun ha hat =>
    (div_le_one (ha.trans_le hat)).2 hat
  have r1 := r h1 (by linarith : α 1 ≤ p); have r2 := r h2 (by linarith : α 2 ≤ q)
  have r4 := r h4 (by linarith : α 4 ≤ p); have r5 := r h5 (by linarith : α 5 ≤ x)
  have r6 := r h6 (by linarith : α 6 ≤ x); have r7 := r h7 (by linarith : α 7 ≤ q)
  have hg1 : α 4 / p * (α 5 / x) * (α 6 / x) * (α 7 / q) ≤ 1 :=
    one_mul_one (one_mul_one (one_mul_one r4 (by positivity) r5) (by positivity) r6)
      (by positivity) r7
  have hf2 : f ≤ α 1 * α 2 * α 4 * α 5 * α 6 * α 7 / (x * p * q) ^ 2 := by
    have : f = α 1 * α 2 * α 4 * α 5 * α 6 * α 7 / (x * p * q) ^ 2 *
        (α 4 / p * (α 5 / x) * (α 6 / x) * (α 7 / q)) := by rw [hf]; field_simp
    rw [this]; exact mul_le_of_le_one_right (by positivity) hg1
  have hf1 : f ≤ 1 := by
    refine hf2.trans ?_
    have : α 1 * α 2 * α 4 * α 5 * α 6 * α 7 / (x * p * q) ^ 2 =
        α 1 / p * (α 2 / q) * (α 4 / p * (α 5 / x) * (α 6 / x) * (α 7 / q)) := by field_simp
    rw [this]
    exact one_mul_one (one_mul_one r1 (by positivity) r2) (by positivity) hg1
  have k3 : (L * cShpN α) ^ 6 ≤ C ^ 6 * (x * p * q) ^ 2 := by
    have : (L * cShpN α) * (L * cShpN α) * (L * cShpN α) ≤ C * x * (C * p) * (C * q) := by gcongr
    calc (L * cShpN α) ^ 6 = ((L * cShpN α) * (L * cShpN α) * (L * cShpN α)) ^ 2 := by ring
      _ ≤ (C * x * (C * p) * (C * q)) ^ 2 := by gcongr
      _ = _ := by ring
  have k6 : (f * L) ^ 6 ≤ C ^ 6 * cShpR α := by
    have eR : cShpR α = α 1 * α 2 * α 4 * α 5 * α 6 * α 7 / cShpN α ^ 6 := by
      unfold cShpR; field_simp
    rw [eR, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc (f * L) ^ 6 * cShpN α ^ 6 = f ^ 6 * (L * cShpN α) ^ 6 := by ring
      _ ≤ f * (C ^ 6 * (x * p * q) ^ 2) := by
          gcongr
          simpa using pow_le_pow_of_le_one hf0.le hf1 (by norm_num : 1 ≤ 6)
      _ ≤ α 1 * α 2 * α 4 * α 5 * α 6 * α 7 / (x * p * q) ^ 2 * (C ^ 6 * (x * p * q) ^ 2) := by
          gcongr
      _ = _ := by field_simp
  have k : f * L ≤ C * cShpR α ^ (1 / 6 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) (k6.trans_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast (cShpR α ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hR.le]
    norm_num
  calc α 1 * α 2 * (α 4 * α 5 * α 6 * α 7) ^ 2 * ‖cG d (cP22 α) (cP23 α) (cP33 α)‖
      = cUP α ^ 2 * (f * L) / 64 := by rw [eG, hf, hL]; field_simp
    _ ≤ cUP α ^ 2 * (f * L) := div_le_self (by positivity) (by norm_num)
    _ ≤ cUP α ^ 2 * (C * cShpR α ^ (1 / 6 : ℝ)) := by gcongr
    _ = _ := by ring

/-- **The exponents and the Symanzik polynomial of the block**, compared with its scale. -/
theorem cShp_exponents (h : ∀ i, 0 < α i) : cShpR α ≤ 1 ∧
    cShpN α * cShpR α ^ 2 ≤ cFP α / cUP α ∧ cFP α / cUP α ≤ cShpN α ∧
    cShpN α * cShpR α ^ 2 ≤ α 1 + α 2 ∧ α 1 + α 2 ≤ cShpN α ∧
    cShpN α ^ 2 * cShpR α ≤ cUP α ∧ cUP α ≤ cShpN α ^ 2 := by
  have h1 := h 1; have h2 := h 2; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have hU := cUP_pos h
  have hN := cShpN_pos h
  have hR := cShpR_pos h
  have r : ∀ {a : ℝ}, 0 < a → a ≤ cShpN α → a / cShpN α ≤ 1 := fun ha hat =>
    (div_le_one hN).2 hat
  have r1 := r h1 (by unfold cShpN; linarith); have r2 := r h2 (by unfold cShpN; linarith)
  have r4 := r h4 (by unfold cShpN; linarith); have r5 := r h5 (by unfold cShpN; linarith)
  have r6 := r h6 (by unfold cShpN; linarith); have r7 := r h7 (by unfold cShpN; linarith)
  have g : ∀ {s t : ℝ}, 0 ≤ s → t ≤ 1 → s * t ≤ s := fun hs ht => mul_le_of_le_one_right hs ht
  have R12 : cShpR α ≤ α 1 / cShpN α * (α 2 / cShpN α) := by
    unfold cShpR
    exact (g (by positivity) r7).trans ((g (by positivity) r6).trans
      ((g (by positivity) r5).trans (g (by positivity) r4)))
  have R1 : cShpR α ≤ α 1 / cShpN α := R12.trans (g (by positivity) r2)
  have R15 : cShpR α ≤ α 1 / cShpN α * (α 5 / cShpN α) := by
    refine ((g (by positivity) r7).trans ((g (by positivity) r6).trans ?_) :
      cShpR α ≤ α 1 / cShpN α * (α 5 / cShpN α))
    gcongr
    exact (g (by positivity) r4).trans (g (by positivity) r2)
  have hR1 : cShpR α ≤ 1 := R1.trans r1
  have hUN : cUP α ≤ cShpN α ^ 2 := by
    rw [← sub_nonneg]
    have : cShpN α ^ 2 - cUP α = (α 5 + α 6) ^ 2 + (α 1 + α 4) ^ 2 + (α 2 + α 7) ^ 2 +
        (α 5 + α 6) * ((α 1 + α 4) + (α 2 + α 7)) + (α 1 + α 4) * (α 2 + α 7) := by
      rw [cUP_xpq, cShpN]; ring
    rw [this]; positivity
  refine ⟨hR1, ?_, ?_, ?_, ?_, ?_, hUN⟩
  · have hF : α 1 * α 5 ^ 2 ≤ cFP α := by
      rw [← sub_nonneg]; unfold cFP; ring_nf; positivity
    calc cShpN α * cShpR α ^ 2
        ≤ cShpN α * (α 1 / cShpN α * (α 5 / cShpN α)) ^ 2 := by gcongr
      _ = α 1 * α 5 ^ 2 / cShpN α ^ 2 * (α 1 / cShpN α) := by field_simp
      _ ≤ α 1 * α 5 ^ 2 / cShpN α ^ 2 := g (by positivity) r1
      _ ≤ cFP α / cUP α := div_le_div₀ (cFP_pos h).le hF hU hUN
  · rw [div_le_iff₀ hU, ← sub_nonneg]
    have : cShpN α * cUP α - cFP α =
      α 1 ^ 2 * α 2 + α 1 ^ 2 * α 5 + α 1 ^ 2 * α 6 + α 1 ^ 2 * α 7 + α 1 * α 2 ^ 2 +
      2 * α 1 * α 2 * α 4 + 3 * α 1 * α 2 * α 5 + 3 * α 1 * α 2 * α 6 + 2 * α 1 * α 2 * α 7 +
      2 * α 1 * α 4 * α 5 + 2 * α 1 * α 4 * α 6 + 2 * α 1 * α 4 * α 7 + α 1 * α 5 * α 7 +
      α 1 * α 6 * α 7 + α 2 ^ 2 * α 4 + α 2 ^ 2 * α 5 + α 2 ^ 2 * α 6 + α 2 * α 4 * α 5 +
      α 2 * α 4 * α 6 + 2 * α 2 * α 4 * α 7 + 2 * α 2 * α 5 * α 7 + 2 * α 2 * α 6 * α 7 +
      α 4 * α 5 * α 7 + α 4 * α 6 * α 7 := by
      unfold cShpN cUP cFP; ring
    rw [this]; positivity
  · calc cShpN α * cShpR α ^ 2 ≤ cShpN α * cShpR α := by
          gcongr; simpa using pow_le_pow_of_le_one hR.le hR1 (by norm_num : 1 ≤ 2)
      _ ≤ cShpN α * (α 1 / cShpN α) := by gcongr
      _ = α 1 := by field_simp
      _ ≤ α 1 + α 2 := by linarith
  · unfold cShpN; linarith
  · calc cShpN α ^ 2 * cShpR α ≤ cShpN α ^ 2 * (α 1 / cShpN α * (α 2 / cShpN α)) := by gcongr
      _ = α 1 * α 2 := by field_simp
      _ ≤ cUP α := by
          rw [← sub_nonneg]; unfold cUP; ring_nf; positivity

end QED.ThreeLoopE.SetEF3c
