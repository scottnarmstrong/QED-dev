/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iterated integrals from the base point `0` with arbitrary letters

`mwordK K o w x` is the iterated integral from `0` to `x` along the word `w`, the leftmost
letter being outermost, for a family of kernels `K`. The letter `o` is the base point letter,
with kernel `t⁻¹`; the word `oⁿ` has the value `logⁿ x / n!` (regularized trailing zeros).

`mword w x` is the special case of real letters: the letter `r` has kernel `(t + r)⁻¹`, so it
is the multiple polylogarithm `G(-r₁, …, -rₙ; x)`.

The file proves a bound with explicit dependence on the size of the letters, integrability, the
derivative in the endpoint, and the limit at the base point.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open QED.Polylog.HPL

namespace QED.Polylog

section Definition

variable {α : Type*} [DecidableEq α]

/-- Every letter of the word is the base point letter. -/
def MwordZeros (o : α) (w : List α) : Prop := ∀ a ∈ w, a = o

instance (o : α) (w : List α) : Decidable (MwordZeros o w) :=
  inferInstanceAs (Decidable (∀ a ∈ w, a = o))

omit [DecidableEq α] in
@[simp] theorem mwordZeros_nil (o : α) : MwordZeros o [] := by simp [MwordZeros]

omit [DecidableEq α] in
@[simp] theorem mwordZeros_cons {o a : α} {w : List α} :
    MwordZeros o (a :: w) ↔ a = o ∧ MwordZeros o w := by simp [MwordZeros]

/-- Iterated integral from the base point `0` with kernels `K`; `o` is the base point letter. -/
noncomputable def mwordK (K : α → ℝ → ℝ) (o : α) : List α → ℝ → ℝ
  | [], _ => 1
  | a :: w, x =>
    if MwordZeros o (a :: w) then log x ^ (w.length + 1) / ((w.length + 1).factorial : ℝ)
    else ∫ t in (0 : ℝ)..x, K a t * mwordK K o w t

@[simp] theorem mwordK_nil (K : α → ℝ → ℝ) (o : α) (x : ℝ) : mwordK K o [] x = 1 := by
  simp [mwordK]

theorem mwordK_of_zeros {K : α → ℝ → ℝ} {o : α} {w : List α} (hw : MwordZeros o w) (x : ℝ) :
    mwordK K o w x = log x ^ w.length / (w.length.factorial : ℝ) := by
  cases w with
  | nil => simp
  | cons a w => simp only [mwordK, ite_eq_left hw, List.length_cons]

theorem mwordK_cons {K : α → ℝ → ℝ} {o a : α} {w : List α} (hw : ¬MwordZeros o (a :: w))
    (x : ℝ) : mwordK K o (a :: w) x = ∫ t in (0 : ℝ)..x, K a t * mwordK K o w t := by
  simp only [mwordK, ite_eq_right hw]

/-- The kernel of the real letter `r`, that is of the pole `-r`. -/
noncomputable def mwordKernel (r t : ℝ) : ℝ := (t + r)⁻¹

/-- The multiple polylogarithm `G(-r₁, …, -rₙ; x)` with base point `0`. -/
noncomputable def mword (w : List ℝ) (x : ℝ) : ℝ := mwordK mwordKernel 0 w x

/-- Words over an index type and words over the letters themselves agree. -/
theorem mwordK_eq_mword {K : α → ℝ → ℝ} {o : α} {c : α → ℝ} {w : List α}
    (ho : ∀ a ∈ w, (a = o ↔ c a = 0)) (hK : ∀ a ∈ w, ∀ t, K a t = (t + c a)⁻¹) (x : ℝ) :
    mwordK K o w x = mword (w.map c) x := by
  unfold mword
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    have h : MwordZeros o (a :: w) ↔ MwordZeros 0 ((a :: w).map c) := by
      simp only [MwordZeros, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun b hb => ho b hb
    have ih' := fun t => ih (fun b hb => ho b (List.mem_cons_of_mem _ hb))
      (fun b hb => hK b (List.mem_cons_of_mem _ hb)) t
    by_cases hw : MwordZeros o (a :: w)
    · rw [mwordK_of_zeros hw, mwordK_of_zeros (h.1 hw), List.length_map]
    · rw [mwordK_cons hw, List.map_cons, mwordK_cons (fun hh => hw (h.2 hh))]
      simp only [ih', hK a List.mem_cons_self, mwordKernel]

end Definition

section Bounds

/-- `|log t| ^ n ≤ C (t ^ δ + t ^ (-δ))` for all `t > 0`. -/
theorem mword_log_pow_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → |log t| ^ n ≤ C * (t ^ δ + t ^ (-δ)) := by
  obtain ⟨C, hC, h⟩ := abs_log_pow_le n hδ
  refine ⟨C, hC, fun t ht => ?_⟩
  have h₁ := rpow_pos_of_pos ht δ
  have h₂ := rpow_pos_of_pos ht (-δ)
  rcases le_total t 1 with h1 | h1
  · exact (h t ⟨ht, h1⟩).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  · have := h t⁻¹ ⟨inv_pos.2 ht, inv_le_one_of_one_le₀ h1⟩
    rw [log_inv, abs_neg, inv_rpow ht.le, rpow_neg ht.le, inv_inv] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) hC)

/-- Integrability at the base point from a power bound. -/
theorem mword_intervalIntegrable {g : ℝ → ℝ} {D r b B : ℝ} (hb0 : 0 ≤ b) (hb : b < B)
    (hr : -1 < r) (hc : ContinuousOn g (Ioo 0 B)) (hg : ∀ t ∈ Ioc 0 b, |g t| ≤ D * t ^ r) :
    IntervalIntegrable g volume 0 b := by
  have hint : IntervalIntegrable (fun t => D * t ^ r) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' hr).const_mul D
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb0] at hint ⊢
  refine hint.mono' ((hc.mono fun t ht => ⟨ht.1, ht.2.trans_lt hb⟩).aestronglyMeasurable
    measurableSet_Ioc) ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => by
    rw [Real.norm_eq_abs]; exact hg t ht)

/-- The kernel gain at the base point: it turns a logarithm into a positive power. -/
theorem mword_min_mul_le {ε μ t : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hμ : 0 < μ)
    (hμ' : μ ≤ 1) (ht : 0 < t) :
    min μ⁻¹ t⁻¹ * (t ^ (ε / 2) + t ^ (-(ε / 2))) ≤ 2 * μ ^ (-(2 * ε)) * t ^ (ε - 1) := by
  rcases le_total t μ with h | h
  · have ht1 := h.trans hμ'
    have h1 : t ^ (ε / 2) ≤ t ^ (-(ε / 2)) := rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
    have h2 : t ^ (-(ε / 2)) = t ^ (1 - 3 * ε / 2) * t ^ (ε - 1) := by
      rw [← rpow_add ht]; ring_nf
    have h3 : t ^ (1 - 3 * ε / 2) ≤ μ ^ (1 - 3 * ε / 2) :=
      rpow_le_rpow ht.le h (by linarith)
    have h4 : μ⁻¹ * μ ^ (1 - 3 * ε / 2) ≤ μ ^ (-(2 * ε)) := by
      rw [← rpow_neg_one, ← rpow_add hμ]
      exact rpow_le_rpow_of_exponent_ge hμ hμ' (by linarith)
    have h5 := rpow_pos_of_pos ht (ε - 1)
    calc
      _ ≤ μ⁻¹ * (2 * t ^ (-(ε / 2))) :=
        mul_le_mul (min_le_left _ _) (by linarith) (by positivity) (by positivity)
      _ = 2 * (μ⁻¹ * t ^ (1 - 3 * ε / 2)) * t ^ (ε - 1) := by rw [h2]; ring
      _ ≤ 2 * (μ⁻¹ * μ ^ (1 - 3 * ε / 2)) * t ^ (ε - 1) := by gcongr
      _ ≤ _ := by gcongr
  · have key (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2 * ε) :
        t⁻¹ * t ^ (ε - s) ≤ μ ^ (-(2 * ε)) * t ^ (ε - 1) := by
      have h1 : t⁻¹ * t ^ (ε - s) = t ^ (-s) * t ^ (ε - 1) := by
        rw [← rpow_neg_one, ← rpow_add ht, ← rpow_add ht]; ring_nf
      have h2 : t ^ (-s) ≤ μ ^ (-s) := rpow_le_rpow_of_nonpos hμ h (by linarith)
      have h3 : μ ^ (-s) ≤ μ ^ (-(2 * ε)) :=
        rpow_le_rpow_of_exponent_ge hμ hμ' (by linarith)
      rw [h1]
      exact mul_le_mul_of_nonneg_right (h2.trans h3) (rpow_pos_of_pos ht _).le
    have k1 := key (ε / 2) (by linarith) (by linarith)
    have k2 := key (3 * ε / 2) (by linarith) (by linarith)
    rw [show ε - ε / 2 = ε / 2 by ring] at k1
    rw [show ε - 3 * ε / 2 = -(ε / 2) by ring] at k2
    calc
      _ ≤ t⁻¹ * (t ^ (ε / 2) + t ^ (-(ε / 2))) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ _ := by linarith

variable {α : Type*} [DecidableEq α]

/-- The kernel bounds of a word up to the point `x`, with lower letter size `μ`. -/
def MwordBdd (K : α → ℝ → ℝ) (o : α) (κ μ x : ℝ) (w : List α) : Prop :=
  ∀ a ∈ w, (a = o → ∀ t, K a t = t⁻¹) ∧
    (a ≠ o → ∀ t ∈ Ioc (0 : ℝ) x, |K a t| ≤ κ * min μ⁻¹ t⁻¹)

omit [DecidableEq α] in
theorem MwordBdd.tail {K : α → ℝ → ℝ} {o a : α} {κ μ x : ℝ} {w : List α}
    (h : MwordBdd K o κ μ x (a :: w)) : MwordBdd K o κ μ x w :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

omit [DecidableEq α] in
theorem MwordBdd.mono {K : α → ℝ → ℝ} {o : α} {κ μ x y : ℝ} {w : List α}
    (h : MwordBdd K o κ μ x w) (hy : y ≤ x) : MwordBdd K o κ μ y w :=
  fun b hb => ⟨(h b hb).1, fun hh t ht => (h b hb).2 hh t ⟨ht.1, ht.2.trans hy⟩⟩

omit [DecidableEq α] in
theorem MwordBdd.head_le {K : α → ℝ → ℝ} {o a : α} {κ μ x : ℝ} {w : List α} (hκ : 1 ≤ κ)
    (h : MwordBdd K o κ μ x (a :: w)) {t : ℝ} (ht : t ∈ Ioc 0 x) : |K a t| ≤ κ * t⁻¹ := by
  have ht' := inv_pos.2 ht.1
  by_cases ha : a = o
  · rw [(h a List.mem_cons_self).1 ha, abs_of_pos ht']
    exact le_mul_of_one_le_left ht'.le hκ
  · exact ((h a List.mem_cons_self).2 ha t ht).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith))

/-- **Uniform bound.** A word with a nonzero letter is `O(x ^ ε)`, any word is
`O(x ^ ε + x ^ (-ε))`, on the whole half-line; the constant depends on the letters only through
the power `μ ^ (-2 ε)` of a lower bound `μ`. The third clause bounds the integrand. -/
theorem mwordK_bound (n : ℕ) {ε κ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : α → ℝ → ℝ) (o : α) (w : List α), w.length = n →
      ∀ μ x : ℝ, 0 < μ → μ ≤ 1 → 0 < x → MwordBdd K o κ μ x w →
        |mwordK K o w x| ≤ C * μ ^ (-(2 * ε)) * (x ^ ε + x ^ (-ε)) ∧
        (¬MwordZeros o w → |mwordK K o w x| ≤ C * μ ^ (-(2 * ε)) * x ^ ε) ∧
        ∀ a, MwordBdd K o κ μ x [a] → ¬MwordZeros o (a :: w) →
          |K a x * mwordK K o w x| ≤ C * μ ^ (-(2 * ε)) * x ^ (ε - 1) := by
  -- the integrand clause follows from the two bounds
  have step (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
      (H : ∀ (K : α → ℝ → ℝ) (o : α) (w : List α), w.length = m →
        ∀ μ x : ℝ, 0 < μ → μ ≤ 1 → 0 < x → MwordBdd K o κ μ x w →
          (¬MwordZeros o w → |mwordK K o w x| ≤ C * μ ^ (-(2 * ε)) * x ^ ε)) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ (K : α → ℝ → ℝ) (o : α) (w : List α), w.length = m →
        ∀ μ x : ℝ, 0 < μ → μ ≤ 1 → 0 < x → MwordBdd K o κ μ x w →
          ∀ a, MwordBdd K o κ μ x [a] → ¬MwordZeros o (a :: w) →
            |K a x * mwordK K o w x| ≤ D * μ ^ (-(2 * ε)) * x ^ (ε - 1) := by
    obtain ⟨L, hL, hlog⟩ := mword_log_pow_le m (half_pos hε)
    refine ⟨κ * C + 2 * κ * L, by positivity, fun K o w hw μ x hμ hμ' hx hK a ha hz => ?_⟩
    have hp := rpow_pos_of_pos hμ (-(2 * ε))
    have hq := rpow_pos_of_pos hx (ε - 1)
    have hxx : x ∈ Ioc 0 x := ⟨hx, le_rfl⟩
    by_cases hw' : MwordZeros o w
    · have ha' : a ≠ o := fun e => hz (mwordZeros_cons.2 ⟨e, hw'⟩)
      have h1 := (ha a List.mem_cons_self).2 ha' x hxx
      have h2 : |mwordK K o w x| ≤ L * (x ^ (ε / 2) + x ^ (-(ε / 2))) := by
        rw [mwordK_of_zeros hw', abs_div, abs_pow, Nat.abs_cast, hw]
        exact (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
          (hlog x hx)
      have h3 := mword_min_mul_le hε hε' hμ hμ' hx
      have h4 : 0 ≤ min μ⁻¹ x⁻¹ := le_min (by positivity) (by positivity)
      rw [abs_mul]
      calc
        _ ≤ (κ * min μ⁻¹ x⁻¹) * (L * (x ^ (ε / 2) + x ^ (-(ε / 2)))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = κ * L * (min μ⁻¹ x⁻¹ * (x ^ (ε / 2) + x ^ (-(ε / 2)))) := by ring
        _ ≤ κ * L * (2 * μ ^ (-(2 * ε)) * x ^ (ε - 1)) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ κ * C * μ ^ (-(2 * ε)) * x ^ (ε - 1) := by positivity
          linarith
    · have h1 := ha.head_le hκ hxx
      have h2 := H K o w hw μ x hμ hμ' hx hK hw'
      rw [abs_mul]
      calc
        _ ≤ (κ * x⁻¹) * (C * μ ^ (-(2 * ε)) * x ^ ε) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = κ * C * μ ^ (-(2 * ε)) * x ^ (ε - 1) := by rw [rpow_sub_one hx.ne']; ring
        _ ≤ _ := by
          have : 0 ≤ 2 * κ * L * μ ^ (-(2 * ε)) * x ^ (ε - 1) := by positivity
          linarith
  have zero (m : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (K : α → ℝ → ℝ) (o : α) (w : List α), w.length = m →
      MwordZeros o w → ∀ μ x : ℝ, 0 < μ → μ ≤ 1 → 0 < x →
        |mwordK K o w x| ≤ L * μ ^ (-(2 * ε)) * (x ^ ε + x ^ (-ε)) := by
    obtain ⟨L, hL, hlog⟩ := mword_log_pow_le m hε
    refine ⟨L, hL, fun K o w hw hz μ x hμ hμ' hx => ?_⟩
    have h1 : 1 ≤ μ ^ (-(2 * ε)) := one_le_rpow_of_pos_of_le_one_of_nonpos hμ hμ' (by linarith)
    have h2 := rpow_pos_of_pos hx ε
    have h3 := rpow_pos_of_pos hx (-ε)
    rw [mwordK_of_zeros hz, abs_div, abs_pow, Nat.abs_cast, hw]
    refine (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _))).trans
      ((hlog x hx).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL h1) (by positivity)
  -- assemble the three clauses
  have join (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
      (H : ∀ (K : α → ℝ → ℝ) (o : α) (w : List α), w.length = m →
        ∀ μ x : ℝ, 0 < μ → μ ≤ 1 → 0 < x → MwordBdd K o κ μ x w →
          (¬MwordZeros o w → |mwordK K o w x| ≤ C * μ ^ (-(2 * ε)) * x ^ ε)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : α → ℝ → ℝ) (o : α) (w : List α), w.length = m →
        ∀ μ x : ℝ, 0 < μ → μ ≤ 1 → 0 < x → MwordBdd K o κ μ x w →
          |mwordK K o w x| ≤ C * μ ^ (-(2 * ε)) * (x ^ ε + x ^ (-ε)) ∧
          (¬MwordZeros o w → |mwordK K o w x| ≤ C * μ ^ (-(2 * ε)) * x ^ ε) ∧
          ∀ a, MwordBdd K o κ μ x [a] → ¬MwordZeros o (a :: w) →
            |K a x * mwordK K o w x| ≤ C * μ ^ (-(2 * ε)) * x ^ (ε - 1) := by
    obtain ⟨D, hD, h1⟩ := step m C hC H
    obtain ⟨L, hL, h2⟩ := zero m
    refine ⟨C + D + L, by positivity, fun K o w hw μ x hμ hμ' hx hK => ?_⟩
    have hp := rpow_pos_of_pos hμ (-(2 * ε))
    have hq := rpow_pos_of_pos hx (ε - 1)
    have hr := rpow_pos_of_pos hx ε
    have hs := rpow_pos_of_pos hx (-ε)
    have b1 : ¬MwordZeros o w → |mwordK K o w x| ≤ (C + D + L) * μ ^ (-(2 * ε)) * x ^ ε :=
      fun hz => (H K o w hw μ x hμ hμ' hx hK hz).trans (by gcongr; linarith)
    refine ⟨?_, b1, fun a ha hz => (h1 K o w hw μ x hμ hμ' hx hK a ha hz).trans
      (by gcongr; linarith)⟩
    by_cases hz : MwordZeros o w
    · exact (h2 K o w hw hz μ x hμ hμ' hx).trans (by gcongr; linarith)
    · exact (b1 hz).trans (by gcongr; linarith)
  induction n with
  | zero =>
    refine join 0 0 le_rfl fun K o w hw μ x hμ hμ' hx hK hz => ?_
    rw [List.length_eq_zero_iff.1 hw] at hz
    exact (hz (mwordZeros_nil o)).elim
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine join (n + 1) (C / ε) (by positivity) fun K o w hw μ x hμ hμ' hx hK hz => ?_
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    rw [mwordK_cons hz]
    refine (abs_integral_le_of_le_rpow hx.le (r := ε - 1) (by linarith)
      (K := C * μ ^ (-(2 * ε))) fun t ht => ?_).trans (le_of_eq (by
        rw [sub_add_cancel]; ring))
    refine (h K o w (by simpa using hw) μ t hμ hμ' ht.1 (hK.tail.mono ht.2)).2.2 a ?_ hz
    intro b hb
    rw [List.mem_singleton.1 hb]
    exact (hK.mono ht.2) a List.mem_cons_self

end Bounds

section Calculus

variable {α : Type*} [DecidableEq α]

/-- Conditions on the kernel of one letter for iterated integrals on `(0, B)`. -/
structure MwordGood (K : α → ℝ → ℝ) (o : α) (B : ℝ) (a : α) : Prop where
  /-- The base point letter has kernel `t⁻¹`. -/
  zero : a = o → ∀ t, K a t = t⁻¹
  /-- Kernels are continuous inside the interval. -/
  cont : ContinuousOn (K a) (Ioo 0 B)
  /-- Other kernels are bounded away from the right endpoint. -/
  bdd : a ≠ o → ∀ b < B, ∃ M : ℝ, ∀ t ∈ Ioc (0 : ℝ) b, |K a t| ≤ M

/-- A real letter that is zero, positive, or beyond the interval is good. -/
theorem mwordGood_real {B r : ℝ} (hr : 0 ≤ r ∨ r ≤ -B) : MwordGood mwordKernel 0 B r := by
  have hne (t : ℝ) (ht : t ∈ Ioo 0 B) : t + r ≠ 0 := by
    rcases hr with h | h
    · linarith [ht.1]
    · linarith [ht.2]
  refine ⟨fun h t => by simp [mwordKernel, h], fun t ht => ?_, fun h b hb => ?_⟩
  · exact ((continuousAt_id.add continuousAt_const).inv₀ (hne t ht)).continuousWithinAt
  · rcases hr with h' | h'
    · have hr' : 0 < r := lt_of_le_of_ne h' (Ne.symm h)
      refine ⟨r⁻¹, fun t ht => ?_⟩
      have := ht.1
      rw [mwordKernel, abs_of_pos (by positivity)]
      exact inv_anti₀ hr' (by linarith)
    · refine ⟨(B - b)⁻¹, fun t ht => ?_⟩
      have h1 : 0 < B - b := sub_pos.2 hb
      rw [mwordKernel, abs_inv, abs_of_neg (by linarith [ht.2])]
      exact inv_anti₀ h1 (by linarith [ht.2])

variable {K : α → ℝ → ℝ} {o : α} {B : ℝ}

omit [DecidableEq α] in
theorem mwordGood_bdd {w : List α} (hw : ∀ a ∈ w, MwordGood K o B a) {b : ℝ} (hb : b < B) :
    ∃ κ : ℝ, 1 ≤ κ ∧ MwordBdd K o κ 1 b w := by
  induction w with
  | nil => exact ⟨1, le_rfl, fun a ha => by simp at ha⟩
  | cons a w ih =>
    obtain ⟨κ, hκ, h⟩ := ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
    have ha := hw a List.mem_cons_self
    obtain ⟨M, hM⟩ : ∃ M : ℝ, a ≠ o → ∀ t ∈ Ioc (0 : ℝ) b, |K a t| ≤ M := by
      by_cases hh : a = o
      · exact ⟨0, fun h => (h hh).elim⟩
      · obtain ⟨M, h⟩ := ha.bdd hh b hb
        exact ⟨M, fun _ => h⟩
    have hmin (t : ℝ) (ht : t ∈ Ioc 0 b) : 0 ≤ min (1 : ℝ)⁻¹ t⁻¹ :=
      le_min (by norm_num) (inv_nonneg.2 ht.1.le)
    refine ⟨max κ (|M| * max 1 b), hκ.trans (le_max_left _ _), fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · refine ⟨ha.zero, fun hh t ht => (hM hh t ht).trans ?_⟩
      have h1 : 1 ≤ max 1 b * min (1 : ℝ)⁻¹ t⁻¹ := by
        rw [inv_one]
        rcases le_total 1 t⁻¹ with h | h
        · rw [min_eq_left h, mul_one]; exact le_max_left _ _
        · rw [min_eq_right h, ← div_eq_mul_inv, le_div_iff₀ ht.1, one_mul]
          exact ht.2.trans (le_max_right _ _)
      calc
        M ≤ |M| * 1 := by rw [mul_one]; exact le_abs_self M
        _ ≤ |M| * (max 1 b * min (1 : ℝ)⁻¹ t⁻¹) := by gcongr
        _ = |M| * max 1 b * min (1 : ℝ)⁻¹ t⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hmin t ht)
    · refine ⟨(h c hc).1, fun hh t ht => ((h c hc).2 hh t ht).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hmin t ht)

/-- Local bounds on `(0, b]`, `b < B`, for a word and for the integrand of a longer word. -/
theorem mwordK_local_bound {w : List α} (hw : ∀ a ∈ w, MwordGood K o B a) {b ε : ℝ} (hb : b < B)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) b, |mwordK K o w t| ≤ C * (t ^ ε + t ^ (-ε)) ∧
      (¬MwordZeros o w → |mwordK K o w t| ≤ C * t ^ ε) := by
  obtain ⟨κ, hκ, h⟩ := mwordGood_bdd hw hb
  obtain ⟨C, hC, H⟩ := mwordK_bound (α := α) w.length hε hε' hκ
  refine ⟨C, hC, fun t ht => ?_⟩
  have := H K o w rfl 1 t one_pos le_rfl ht.1 (h.mono ht.2)
  simp only [one_rpow, mul_one] at this
  exact ⟨this.1, this.2.1⟩

theorem mwordK_integrand_bound {a : α} {w : List α} (hw : ∀ c ∈ a :: w, MwordGood K o B c)
    (hz : ¬MwordZeros o (a :: w)) {b ε : ℝ} (hb : b < B) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) b, |K a t * mwordK K o w t| ≤ C * t ^ (ε - 1) := by
  obtain ⟨κ, hκ, h⟩ := mwordGood_bdd hw hb
  obtain ⟨C, hC, H⟩ := mwordK_bound (α := α) w.length hε hε' hκ
  refine ⟨C, hC, fun t ht => ?_⟩
  have := (H K o w rfl 1 t one_pos le_rfl ht.1 (h.tail.mono ht.2)).2.2 a (fun c hc => by
    rw [List.mem_singleton.1 hc]; exact (h.mono ht.2) a List.mem_cons_self) hz
  simpa only [one_rpow, mul_one] using this

theorem mwordK_continuousOn {w : List α} (hw : ∀ a ∈ w, MwordGood K o B a) :
    ContinuousOn (mwordK K o w) (Ioo 0 B) := by
  induction w with
  | nil => exact continuousOn_const.congr fun x _ => mwordK_nil K o x
  | cons a w ih =>
    have hc := ih fun c hc => hw c (List.mem_cons_of_mem _ hc)
    by_cases hz : MwordZeros o (a :: w)
    · refine ContinuousOn.congr ?_ fun x _ => mwordK_of_zeros hz x
      exact ((continuousOn_log.mono fun _ ht => ht.1.ne').pow _).div_const _
    · intro x hx
      obtain ⟨b, hxb, hbB⟩ := exists_between hx.2
      obtain ⟨C, _, h⟩ := mwordK_integrand_bound hw hz hbB (ε := 1 / 4) (by norm_num) le_rfl
      have hf := (hw a List.mem_cons_self).cont.mul hc
      have hI := mword_intervalIntegrable (hx.1.le.trans hxb.le) hbB (by norm_num) hf h
      have := intervalIntegral.continuousOn_primitive_interval' hI
        (by rw [uIcc_of_le (hx.1.le.trans hxb.le)]; exact ⟨le_rfl, hx.1.le.trans hxb.le⟩)
      rw [uIcc_of_le (hx.1.le.trans hxb.le)] at this
      refine ((this.continuousAt (Icc_mem_nhds hx.1 hxb)).congr ?_).continuousWithinAt
      exact Eventually.of_forall fun y => (mwordK_cons hz y).symm

theorem mwordK_integrable {a : α} {w : List α} (hw : ∀ c ∈ a :: w, MwordGood K o B c)
    (hz : ¬MwordZeros o (a :: w)) {x : ℝ} (hx : x ∈ Ioo 0 B) :
    IntervalIntegrable (fun t => K a t * mwordK K o w t) volume 0 x := by
  obtain ⟨C, _, h⟩ := mwordK_integrand_bound hw hz hx.2 (ε := 1 / 4) (by norm_num) le_rfl
  exact mword_intervalIntegrable hx.1.le hx.2 (by norm_num) ((hw a List.mem_cons_self).cont.mul
    (mwordK_continuousOn fun c hc => hw c (List.mem_cons_of_mem _ hc))) h

/-- **Derivative in the endpoint.** -/
theorem mwordK_hasDerivAt {a : α} {w : List α} (hw : ∀ c ∈ a :: w, MwordGood K o B c) {x : ℝ}
    (hx : x ∈ Ioo 0 B) : HasDerivAt (mwordK K o (a :: w)) (K a x * mwordK K o w x) x := by
  by_cases hz : MwordZeros o (a :: w)
  · obtain ⟨ha, hz'⟩ := mwordZeros_cons.1 hz
    rw [show mwordK K o (a :: w) = fun t =>
        log t ^ (w.length + 1) / ((w.length + 1).factorial : ℝ) from
      funext (mwordK_of_zeros hz), (hw a List.mem_cons_self).zero ha, mwordK_of_zeros hz']
    exact hasDerivAt_log_pow_div hx.1
  · have hc := (hw a List.mem_cons_self).cont.mul
      (mwordK_continuousOn fun c hc => hw c (List.mem_cons_of_mem _ hc))
    have hD := intervalIntegral.integral_hasDerivAt_right (mwordK_integrable hw hz hx)
      (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
    exact hD.congr_of_eventuallyEq (Eventually.of_forall fun t => mwordK_cons hz t)

/-- A word with a nonzero letter tends to `0` at the base point. -/
theorem mwordK_tendsto_zero {w : List α} (hB : 0 < B) (hw : ∀ a ∈ w, MwordGood K o B a)
    (hz : ¬MwordZeros o w) : Tendsto (mwordK K o w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, h⟩ := mwordK_local_bound hw (half_lt_self hB) (ε := 1 / 4) (by norm_num) le_rfl
  exact tendsto_zero_of_abs_le_rpow (by norm_num) (half_pos hB) fun t ht => (h t ht).2 hz

end Calculus

section Real

/-- Derivative of a word with nonnegative letters on the half-line. -/
theorem mword_hasDerivAt {a : ℝ} {w : List ℝ} (hw : ∀ r ∈ a :: w, 0 ≤ r) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mword (a :: w)) ((x + a)⁻¹ * mword w x) x :=
  mwordK_hasDerivAt (B := x + 1) (fun c hc => mwordGood_real (Or.inl (hw c hc)))
    ⟨hx, by linarith⟩

theorem mword_continuousOn {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) :
    ContinuousOn (mword w) (Ioi 0) := by
  intro x hx
  exact ((mwordK_continuousOn (B := x + 1) fun c hc => mwordGood_real (Or.inl (hw c hc)))
    |>.continuousAt (Ioo_mem_nhds hx (by linarith))).continuousWithinAt

@[simp] theorem mword_nil (x : ℝ) : mword [] x = 1 := mwordK_nil _ _ _

/-- Bounds for letters that are `0` or at least `μ`, uniform on the half-line. -/
theorem mwordBdd_real {w : List ℝ} {μ : ℝ} (hμ : 0 < μ) (hw : ∀ r ∈ w, r = 0 ∨ μ ≤ r) (x : ℝ) :
    MwordBdd mwordKernel 0 1 μ x w := by
  refine fun r hr => ⟨fun h t => by simp [mwordKernel, h], fun h t ht => ?_⟩
  have h1 := (hw r hr).resolve_left h
  have h2 := ht.1
  rw [mwordKernel, abs_of_pos (by linarith [inv_pos.2 (by linarith : 0 < t + r)]), one_mul]
  exact le_min (inv_anti₀ hμ (by linarith)) (inv_anti₀ h2 (by linarith))

end Real

end QED.Polylog

end
