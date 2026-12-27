/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.TailTriangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The twelve loop functions for one short and two long sides

`Slots U q ε a b c a' b' c'`: one of the three squares is `q²` in both triples, the two others are
`U²` in the first triple and between `U²` and `(1 + ε) U²` in the second.

* `loopInt_bounds`: the loop integrands at the second triple, those of the last eight multiplied by
  `U²`, are at most `loopSize i` times `majorant U q`, the sum of the three inverse squares, and
  they differ from those at the first triple by at most `ε * loopChange i * majorant U q`.
-/

@[expose] public section

open MeasureTheory Set
open QED.TotalProof.Lbl

namespace QED.FourLoop.SetFourA.Num.Tail

/-! ### Small relative changes -/

/-- The number `u'` is at most `u`, and the relative change is at most `ε`. -/
structure Near (ε u' u : ℝ) : Prop where
  nonneg : 0 ≤ u'
  le : u' ≤ u
  sub_le : u - u' ≤ ε * u

theorem Near.mul {ε₁ ε₂ a a' b b' : ℝ} (h₁ : Near ε₁ a' a) (h₂ : Near ε₂ b' b) (hε : 0 ≤ ε₂) :
    Near (ε₁ + ε₂) (a' * b') (a * b) where
  nonneg := mul_nonneg h₁.nonneg h₂.nonneg
  le := mul_le_mul h₁.le h₂.le h₂.nonneg (h₁.nonneg.trans h₁.le)
  sub_le := by
    have hb := h₂.nonneg.trans h₂.le
    have k₁ := mul_le_mul_of_nonneg_right h₁.sub_le hb
    have k₂ := mul_le_mul_of_nonneg_left h₂.sub_le h₁.nonneg
    have k₃ := mul_le_mul_of_nonneg_right h₁.le (mul_nonneg hε hb)
    linarith

theorem Near.abs_le {ε a a' : ℝ} (h : Near ε a' a) : |a' - a| ≤ ε * a := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.le)]
  exact h.sub_le

/-! ### The squares -/

/-- A long side: `U²` in the first triple, slightly larger in the second. -/
def Long (U ε b b' : ℝ) : Prop := b = U ^ 2 ∧ U ^ 2 ≤ b' ∧ b' ≤ (1 + ε) * U ^ 2

/-- A short side. -/
def Short (q a a' : ℝ) : Prop := a = q ^ 2 ∧ a' = q ^ 2

/-- One short side and two long sides. -/
def Slots (U q ε a b c a' b' c' : ℝ) : Prop :=
  (Short q a a' ∧ Long U ε b b' ∧ Long U ε c c') ∨ (Short q b b' ∧ Long U ε a a' ∧ Long U ε c c') ∨
    (Short q c c' ∧ Long U ε a a' ∧ Long U ε b b')

variable {U q ε a b c a' b' c' : ℝ}

theorem Slots.swap_first (h : Slots U q ε a b c a' b' c') : Slots U q ε b a c b' a' c' := by
  unfold Slots at *; tauto

theorem Slots.swap_last (h : Slots U q ε a b c a' b' c') : Slots U q ε a c b a' c' b' := by
  unfold Slots at *; tauto

/-- The three squares of the first triple. -/
theorem Slots.start (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) : Slots U q ε a b c a b c := by
  have l {b b' : ℝ} (h : Long U ε b b') : Long U ε b b :=
    ⟨h.1, h.1.ge, by rw [h.1]; nlinarith [sq_nonneg U]⟩
  have s {b b' : ℝ} (h : Short q b b') : Short q b b := ⟨h.1, h.1⟩
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact Or.inl ⟨s h₁, l h₂, l h₃⟩
  · exact Or.inr (Or.inl ⟨s h₁, l h₂, l h₃⟩)
  · exact Or.inr (Or.inr ⟨s h₁, l h₂, l h₃⟩)

/-- The sum of the three inverse squares. -/
noncomputable def majorant (U q : ℝ) (p : ℝ × ℝ) : ℝ := ∑ k, (shortForm U q p k ^ 2)⁻¹

theorem inv_sq_le_majorant (U q : ℝ) (p : ℝ × ℝ) (k : Fin 3) :
    (shortForm U q p k ^ 2)⁻¹ ≤ majorant U q p :=
  Finset.single_le_sum (f := fun k => (shortForm U q p k ^ 2)⁻¹)
    (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) (Finset.mem_univ k)

/-- A denominator `D'` and its value `D` at the first triple: the inverses are near to each other,
and their squares are below the majorant. -/
structure Control (U q ε : ℝ) (p : ℝ × ℝ) (D' D : ℝ) : Prop where
  near : Near ε D'⁻¹ D⁻¹
  sq_le : D⁻¹ * D⁻¹ ≤ majorant U q p

theorem Control.of_le {p : ℝ × ℝ} (hp : p ∈ feynTri) {D D' : ℝ} (k : Fin 3)
    (h : shortForm U q p k ≤ D) (h₁ : D ≤ D') (h₂ : D' - D ≤ ε * D) : Control U q ε p D' D := by
  have h₀ := one_le_shortForm U q hp k
  have hD : 0 < D := by linarith
  have hD' : 0 < D' := by linarith
  refine ⟨⟨by positivity, by gcongr, ?_⟩, ?_⟩
  · have e : D⁻¹ - D'⁻¹ = (D' - D) * D⁻¹ * D'⁻¹ := by field_simp
    have k₁ : (D' - D) * D⁻¹ * D'⁻¹ ≤ (D' - D) * D⁻¹ * D⁻¹ := by
      have : 0 ≤ (D' - D) * D⁻¹ := mul_nonneg (by linarith) (by positivity)
      gcongr
    have k₂ : (D' - D) * D⁻¹ * D⁻¹ ≤ ε * D * D⁻¹ * D⁻¹ := by gcongr
    have k₃ : ε * D * D⁻¹ * D⁻¹ = ε * D⁻¹ := by field_simp
    linarith
  · refine le_trans ?_ (inv_sq_le_majorant U q p k)
    rw [← mul_inv, ← sq]
    gcongr

theorem shortForm_zero (U q : ℝ) (x y : ℝ) : shortForm U q (x, y) 0 =
    1 + U ^ 2 * (x * y + x * (1 - x - y)) + q ^ 2 * (y * (1 - x - y)) := rfl

theorem shortForm_one (U q : ℝ) (x y : ℝ) : shortForm U q (x, y) 1 =
    1 + U ^ 2 * (x * y + y * (1 - x - y)) + q ^ 2 * (x * (1 - x - y)) := rfl

theorem shortForm_two (U q : ℝ) (x y : ℝ) : shortForm U q (x, y) 2 =
    1 + U ^ 2 * (x * (1 - x - y) + y * (1 - x - y)) + q ^ 2 * (x * y) := rfl

/-- The products of the coordinates which occur below. -/
theorem products {x y : ℝ} (hp : (x, y) ∈ feynTri) (U : ℝ) :
    (0 < x ∧ 0 < y ∧ 0 < 1 - x - y) ∧ (0 ≤ x * y ∧ 0 ≤ x * (1 - x - y) ∧ 0 ≤ y * (1 - x - y)) ∧
      (0 ≤ x * y * (1 - x - y) ∧ x * y * (1 - x - y) ≤ x * y ∧
        x * y * (1 - x - y) ≤ x * (1 - x - y)) ∧
      (0 ≤ U ^ 2 * (x * y) ∧ 0 ≤ U ^ 2 * (x * (1 - x - y)) ∧ 0 ≤ U ^ 2 * (y * (1 - x - y))) ∧
        U ^ 2 * (x * y * (1 - x - y)) ≤ U ^ 2 * (x * y) ∧
          U ^ 2 * (x * y * (1 - x - y)) ≤ U ^ 2 * (x * (1 - x - y)) := by
  obtain ⟨hx, hy, hxy⟩ : 0 < x ∧ 0 < y ∧ x + y < 1 := hp
  have hz : 0 < 1 - x - y := by linarith
  have n₁ : x * y * (1 - x - y) ≤ x * y := mul_le_of_le_one_right (by positivity) (by linarith)
  have n₂ : x * y * (1 - x - y) ≤ x * (1 - x - y) :=
    (by ring : x * y * (1 - x - y) = x * (1 - x - y) * y).le.trans
      (mul_le_of_le_one_right (by positivity) (by linarith))
  exact ⟨⟨hx, hy, hz⟩, ⟨by positivity, by positivity, by positivity⟩, ⟨by positivity, n₁, n₂⟩,
    ⟨by positivity, by positivity, by positivity⟩, by gcongr, by gcongr⟩

/-- The two bounds which a denominator needs, from the products with the three squares. -/
theorem control_of_products {x y : ℝ} (hp : (x, y) ∈ feynTri) (hε : 0 ≤ ε) (k : Fin 3) {D D' n : ℝ}
    {m₁ m₂ m₃ : ℝ} (hm : 0 ≤ m₃) (e : shortForm U q (x, y) k = 1 + U ^ 2 * (m₁ + m₂) + q ^ 2 * m₃)
    {β β' γ γ' : ℝ} (hβ : Long U ε β β') (hγ : Long U ε γ γ') (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (eD : D = 1 + β * m₁ + γ * m₂ + q ^ 2 * m₃) (eD' : D' = 1 + β' * m₁ + γ' * m₂ + q ^ 2 * m₃)
    (hn : n ≤ U ^ 2 * m₁ ∨ n ≤ U ^ 2 * m₂) : Control U q ε (x, y) D' D ∧ n * D⁻¹ ≤ 1 := by
  have h₀ := one_le_shortForm U q hp k
  obtain ⟨rfl, l₁, l₂⟩ := hβ
  obtain ⟨rfl, l₃, l₄⟩ := hγ
  have i₁ := mul_le_mul_of_nonneg_right l₁ h₁
  have i₂ := mul_le_mul_of_nonneg_right l₂ h₁
  have i₃ := mul_le_mul_of_nonneg_right l₃ h₂
  have i₄ := mul_le_mul_of_nonneg_right l₄ h₂
  have t := mul_nonneg hε (mul_nonneg (sq_nonneg q) hm)
  have a₁ := mul_nonneg (sq_nonneg U) h₁
  have a₂ := mul_nonneg (sq_nonneg U) h₂
  have a₃ := mul_nonneg (sq_nonneg q) hm
  have hD : 0 < D := by rw [eD]; linarith
  refine ⟨Control.of_le hp k (by rw [e, eD]; linarith) (by rw [eD, eD']; linarith) ?_, ?_⟩
  · rw [eD, eD']; linarith
  · rw [← div_eq_mul_inv, div_le_one hD, eD]
    rcases hn with hn | hn <;> linarith

/-- The denominator with three terms. -/
theorem control_denA (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) {x y : ℝ}
    (hp : (x, y) ∈ feynTri) :
    Control U q ε (x, y) (denA a' b' c' x y) (denA a b c x y) ∧
      U ^ 2 * (x * y * (1 - x - y)) * (denA a b c x y)⁻¹ ≤ 1 := by
  obtain ⟨-, ⟨m₁, m₂, m₃⟩, -, -, o₁, o₂⟩ := products hp U
  rcases h with ⟨⟨rfl, rfl⟩, k₁, k₂⟩ | ⟨⟨rfl, rfl⟩, k₁, k₂⟩ | ⟨⟨rfl, rfl⟩, k₁, k₂⟩
  · exact control_of_products hp hε 2 m₁ (shortForm_two U q x y) k₁ k₂ m₂ m₃
      (by simp only [denA]; ring) (by simp only [denA]; ring) (Or.inl o₂)
  · exact control_of_products hp hε 1 m₂ (shortForm_one U q x y) k₁ k₂ m₁ m₃
      (by simp only [denA]; ring) (by simp only [denA]; ring) (Or.inl o₁)
  · exact control_of_products hp hε 0 m₃ (shortForm_zero U q x y) k₁ k₂ m₁ m₂
      rfl rfl (Or.inl o₁)

/-- The denominator with two terms. -/
theorem control_denB (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hq : 0 ≤ q) (hqU : q ≤ U)
    {x y : ℝ} (hp : (x, y) ∈ feynTri) :
    Control U q ε (x, y) (denB a' b' x y) (denB a b x y) ∧
      U ^ 2 * (x * y) * (denB a b x y)⁻¹ ≤ 1 := by
  obtain ⟨-, ⟨m₁, m₂, m₃⟩, -, ⟨w₁, w₂, w₃⟩, -, -⟩ := products hp U
  have t₁ := mul_nonneg (sq_nonneg q) m₁
  have t₂ := mul_nonneg (sq_nonneg q) m₂
  have t₃ := mul_nonneg (sq_nonneg q) m₃
  have small {D : ℝ} (hD : 0 < D) (h : U ^ 2 * (x * y) ≤ D) : U ^ 2 * (x * y) * D⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one hD).mpr h
  have grow {β β' m : ℝ} (hβ : Long U ε β β') (hm : 0 ≤ m) :
      U ^ 2 * m ≤ β' * m ∧ β' * m ≤ (1 + ε) * U ^ 2 * m :=
    ⟨mul_le_mul_of_nonneg_right hβ.2.1 hm, mul_le_mul_of_nonneg_right hβ.2.2 hm⟩
  have v₁ := mul_nonneg hε t₁
  have v₂ := mul_nonneg hε t₂
  have v₃ := mul_nonneg hε t₃
  rcases h with ⟨⟨rfl, rfl⟩, k₁, k₂⟩ | ⟨⟨rfl, rfl⟩, k₁, k₂⟩ | ⟨-, k₁, k₂⟩
  · obtain ⟨g₁, g₂⟩ := grow k₁ m₁
    obtain ⟨g₃, g₄⟩ := grow k₁ m₃
    obtain ⟨rfl, -, -⟩ := k₁
    have e (β : ℝ) : denB (q ^ 2) β x y = 1 + β * (x * y) + β * (y * (1 - x - y)) +
      q ^ 2 * (x * (1 - x - y)) + q ^ 2 * (x * y) := by rw [denB]; ring
    refine ⟨Control.of_le hp 1 ?_ ?_ ?_, small ?_ ?_⟩ <;>
      simp only [e, shortForm_one] <;> linarith
  · obtain ⟨g₁, g₂⟩ := grow k₁ m₁
    obtain ⟨g₃, g₄⟩ := grow k₁ m₂
    obtain ⟨rfl, -, -⟩ := k₁
    have e (β : ℝ) : denB β (q ^ 2) x y = 1 + β * (x * y) + β * (x * (1 - x - y)) +
      q ^ 2 * (y * (1 - x - y)) + q ^ 2 * (x * y) := by rw [denB]; ring
    refine ⟨Control.of_le hp 0 ?_ ?_ ?_, small ?_ ?_⟩ <;>
      simp only [e, shortForm_zero] <;> linarith
  · obtain ⟨g₁, g₂⟩ := grow k₁ m₁
    obtain ⟨g₃, g₄⟩ := grow k₁ m₂
    obtain ⟨g₅, g₆⟩ := grow k₂ m₁
    obtain ⟨g₇, g₈⟩ := grow k₂ m₃
    obtain ⟨rfl, -, -⟩ := k₁
    obtain ⟨rfl, -, -⟩ := k₂
    have e (β γ : ℝ) : denB β γ x y = 1 + β * (x * y) + β * (x * (1 - x - y)) +
      γ * (x * y) + γ * (y * (1 - x - y)) := by rw [denB]; ring
    have hqU' : q ^ 2 ≤ U ^ 2 := by gcongr
    have s := mul_le_mul_of_nonneg_right hqU' m₃
    refine ⟨Control.of_le hp 0 ?_ ?_ ?_, small ?_ ?_⟩ <;>
      simp only [e, shortForm_zero] <;> linarith

/-- The products of two inverse denominators. -/
theorem Control.mul_le {p : ℝ × ℝ} {D D' E E' : ℝ} (h₁ : Control U q ε p D' D)
    (h₂ : Control U q ε p E' E) : D⁻¹ * E⁻¹ ≤ majorant U q p := by
  nlinarith [h₁.sq_le, h₂.sq_le, sq_nonneg (D⁻¹ - E⁻¹)]

/-- The combination of the three squares in the numerator of the fourth kind. -/
theorem slots_combination (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hq : 0 ≤ q) (hqU : q ≤ U) :
    |a' - b' + c'| ≤ 2 * (1 + ε) * U ^ 2 ∧ |a - b + c| ≤ 2 * U ^ 2 ∧
      |(a' - b' + c') - (a - b + c)| ≤ 2 * ε * U ^ 2 := by
  have hqU' : q ^ 2 ≤ U ^ 2 := by gcongr
  have h₀ := sq_nonneg q
  have t := mul_nonneg hε (sq_nonneg U)
  simp only [abs_le]
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, k₁, k₂⟩, rfl, k₃, k₄⟩ |
    ⟨⟨rfl, rfl⟩, ⟨rfl, k₁, k₂⟩, rfl, k₃, k₄⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, k₁, k₂⟩, rfl, k₃, k₄⟩ <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### One term -/

theorem Near.scale {n u u' : ℝ} (h : Near ε u' u) (hn : 0 ≤ n) : Near ε (n * u') (n * u) where
  nonneg := mul_nonneg hn h.nonneg
  le := mul_le_mul_of_nonneg_left h.le hn
  sub_le := by linarith [mul_le_mul_of_nonneg_left h.sub_le hn]

/-- The value and the change of a term with a bounded coefficient. -/
theorem Near.term {δ u u' K g C : ℝ} (h : Near δ u' u) (hδ : 0 ≤ δ) (hK : u ≤ K) (hg : |g| ≤ C) :
    |g * u'| ≤ C * K ∧ |g * u' - g * u| ≤ δ * (C * K) := by
  have hC := (abs_nonneg _).trans hg
  have hu := h.nonneg.trans h.le
  constructor
  · rw [abs_mul, abs_of_nonneg h.nonneg]
    exact mul_le_mul hg (h.le.trans hK) h.nonneg hC
  · rw [← mul_sub, abs_mul]
    calc _ ≤ C * (δ * u) := mul_le_mul hg h.abs_le (abs_nonneg _) hC
      _ ≤ C * (δ * K) := by gcongr
      _ = _ := by ring

theorem add_term {s s' t t' S T δ : ℝ} (h₁ : |s'| ≤ S ∧ |s' - s| ≤ δ * S)
    (h₂ : |t'| ≤ T ∧ |t' - t| ≤ δ * T) : |s' + t'| ≤ S + T ∧ |s' + t' - (s + t)| ≤ δ * (S + T) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h₁.1 h₂.1), ?_⟩
  rw [show s' + t' - (s + t) = (s' - s) + (t' - t) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith [h₁.2, h₂.2]

theorem abs_mul_le_left {g f C : ℝ} (hg : |g| ≤ C) (hf : |f| ≤ 1) : |g * f| ≤ C := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans hg

theorem abs_number_mul_le {n g d C : ℝ} (hg : |g| ≤ d) (h : |n| * d ≤ C) : |n * g| ≤ C := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans h

/-- The bounds of the polynomial factors. -/
theorem factors {x y : ℝ} (hp : (x, y) ∈ feynTri) :
    (|x * y| ≤ 1 / 4 ∧ |x * (1 - x - y)| ≤ 1 / 4 ∧ |(x + y) * (1 - x - y)| ≤ 1 / 4 ∧
      |y * (1 - y)| ≤ 1 / 4 ∧ |x * (1 - x)| ≤ 1 / 4) ∧
      (|1 - 2 * x| ≤ 1 ∧ |1 - 2 * y| ≤ 1 ∧ |x - y| ≤ 1) ∧
        |(2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y| ≤ 1 / 2 := by
  obtain ⟨hx, hy, hxy⟩ : 0 < x ∧ 0 < y ∧ x + y < 1 := hp
  have hz : 0 < 1 - x - y := by linarith
  have m₁ := mul_pos hx hy
  have m₂ := mul_pos hx hz
  have m₃ := mul_pos hy hz
  have m₄ := mul_pos m₁ hz
  have n₁ : x * y * (1 - x - y) ≤ x * y := mul_le_of_le_one_right m₁.le (by linarith)
  simp only [abs_le]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  all_goals nlinarith [sq_nonneg (x - y), sq_nonneg (2 * x - 1), sq_nonneg (2 * y - 1),
    sq_nonneg (2 * (x + y) - 1), sq_nonneg (x - (1 - x - y))]

variable {x y : ℝ}

/-- The first kind. -/
theorem loopP_bounds (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hq : 0 ≤ q) (hqU : q ≤ U)
    (hp : (x, y) ∈ feynTri) : |loopP a' b' c' x y| ≤ 8 * majorant U q (x, y) ∧
      |loopP a' b' c' x y - loopP a b c x y| ≤ ε * 16 * majorant U q (x, y) := by
  obtain ⟨⟨f₁, f₂, -, -, -⟩, ⟨g₁, g₂, -⟩, -⟩ := factors hp
  obtain ⟨A, -⟩ := control_denA h.swap_last hε hp
  obtain ⟨B, -⟩ := control_denB h.swap_last.swap_first.swap_last hε hq hqU hp
  have t₁ := (A.near.mul A.near hε).term (add_nonneg hε hε) (A.mul_le A)
    (g := -16 * (x * (1 - x - y))) (C := 4) (abs_number_mul_le f₂ (by norm_num))
  have t₂ := (A.near.mul B.near hε).term (add_nonneg hε hε) (A.mul_le B)
    (g := -16 * (x * y * (1 - 2 * x) * (1 - 2 * y))) (C := 4) (by
      have := abs_mul_le_left (abs_mul_le_left f₁ g₁) g₂
      exact abs_number_mul_le this (by norm_num))
  have e (a b c : ℝ) : loopP a b c x y = -16 * (x * (1 - x - y)) *
      ((denA a c b x y)⁻¹ * (denA a c b x y)⁻¹) + -16 * (x * y * (1 - 2 * x) * (1 - 2 * y)) *
        ((denA a c b x y)⁻¹ * (denB c b x y)⁻¹) := by
    rw [loopP]; ring
  rw [e, e]
  have := add_term t₁ t₂
  exact ⟨this.1.trans (by linarith), this.2.trans (by linarith)⟩

/-- The fourth kind. -/
theorem loopQ_bounds (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hε₃ : ε ≤ 3) (hq : 0 ≤ q)
    (hqU : q ≤ U) (hp : (x, y) ∈ feynTri) : |loopQ a' b' c' x y| ≤ 74 * majorant U q (x, y) ∧
      |loopQ a' b' c' x y - loopQ a b c x y| ≤ ε * 84 * majorant U q (x, y) := by
  obtain ⟨⟨f₁, -, f₃, -, f₅⟩, ⟨g₁, g₂, -⟩, -⟩ := factors hp
  obtain ⟨-, -, ⟨m, -, -⟩, -, -, -⟩ := products hp U
  obtain ⟨A, n⟩ := control_denA h.swap_last.swap_first hε hp
  obtain ⟨B, -⟩ := control_denB h hε hq hqU hp
  obtain ⟨s₁, s₂, s₃⟩ := slots_combination h hε hq hqU
  have t₂ := (A.near.mul A.near hε).term (add_nonneg hε hε) (A.mul_le A)
    (g := -32 * (x * (1 - x) * ((x + y) * (1 - x - y)))) (C := 2) (by
      refine abs_number_mul_le (d := 1 / 16) ?_ (by norm_num)
      rw [abs_mul]
      exact (mul_le_mul f₅ f₃ (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have t₃ := (A.near.mul B.near hε).term (add_nonneg hε hε) (A.mul_le B)
    (g := -32 * (x * y * (1 - 2 * x) * (1 - 2 * y))) (C := 8) (by
      have := abs_mul_le_left (abs_mul_le_left f₁ g₁) g₂
      exact abs_number_mul_le this (by norm_num))
  have cube := ((A.near.mul A.near hε).mul A.near hε).scale m
  set u := (denA c a b x y)⁻¹ with hu
  set u' := (denA c' a' b' x y)⁻¹ with hu'
  set N := x * y * (1 - x - y) * (u * u * u) with hN
  set N' := x * y * (1 - x - y) * (u' * u' * u') with hN'
  have big : U ^ 2 * N ≤ majorant U q (x, y) := by
    have : U ^ 2 * N = U ^ 2 * (x * y * (1 - x - y)) * u * (u * u) := by rw [hN]; ring
    rw [this]
    exact (mul_le_of_le_one_left (mul_self_nonneg u) n).trans A.sq_le
  have hN₀ : 0 ≤ N := cube.nonneg.trans cube.le
  have U₀ := sq_nonneg U
  have K₀ : 0 ≤ majorant U q (x, y) := (mul_nonneg U₀ hN₀).trans big
  have g : |-32 * ((x + y) * (1 - x - y) * (1 - 2 * x))| ≤ 8 := by
    have := abs_mul_le_left f₃ g₁
    exact abs_number_mul_le this (by norm_num)
  have t₁ : |-32 * ((x + y) * (1 - x - y) * (1 - 2 * x)) * ((a' - b' + c') * N')| ≤
      64 * majorant U q (x, y) := by
    have k : |(a' - b' + c') * N'| ≤ 8 * majorant U q (x, y) := by
      rw [abs_mul, abs_of_nonneg cube.nonneg]
      calc _ ≤ 2 * (1 + ε) * U ^ 2 * N := mul_le_mul s₁ cube.le cube.nonneg (by positivity)
        _ = 2 * (1 + ε) * (U ^ 2 * N) := by ring
        _ ≤ 2 * (1 + 3) * majorant U q (x, y) := by gcongr
        _ = _ := by ring
    rw [abs_mul]
    calc _ ≤ 8 * (8 * majorant U q (x, y)) := mul_le_mul g k (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have t₁' : |-32 * ((x + y) * (1 - x - y) * (1 - 2 * x)) * ((a' - b' + c') * N') -
      -32 * ((x + y) * (1 - x - y) * (1 - 2 * x)) * ((a - b + c) * N)| ≤
        ε * 64 * majorant U q (x, y) := by
    have k : |(a' - b' + c') * N' - (a - b + c) * N| ≤ 8 * ε * majorant U q (x, y) := by
      rw [show (a' - b' + c') * N' - (a - b + c) * N =
        ((a' - b' + c') - (a - b + c)) * N' + (a - b + c) * (N' - N) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul _ N', abs_mul _ (N' - N), abs_of_nonneg cube.nonneg]
      calc _ ≤ 2 * ε * U ^ 2 * N + 2 * U ^ 2 * ((ε + ε + ε) * N) :=
            add_le_add (mul_le_mul s₃ cube.le cube.nonneg (by positivity))
              (mul_le_mul s₂ cube.abs_le (abs_nonneg _) (by positivity))
        _ = 8 * ε * (U ^ 2 * N) := by ring
        _ ≤ _ := by gcongr
    rw [← mul_sub, abs_mul]
    calc _ ≤ 8 * (8 * ε * majorant U q (x, y)) := mul_le_mul g k (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have e (a b c : ℝ) : loopQ a b c x y = -32 * ((x + y) * (1 - x - y) * (1 - 2 * x)) *
      ((a - b + c) * (x * y * (1 - x - y) *
        ((denA c a b x y)⁻¹ * (denA c a b x y)⁻¹ * (denA c a b x y)⁻¹))) +
      (-32 * (x * (1 - x) * ((x + y) * (1 - x - y))) *
        ((denA c a b x y)⁻¹ * (denA c a b x y)⁻¹) + -32 * (x * y * (1 - 2 * x) * (1 - 2 * y)) *
          ((denA c a b x y)⁻¹ * (denB a b x y)⁻¹)) := by
    rw [loopQ]; ring
  rw [e, e, ← hu, ← hu', ← hN, ← hN']
  have t := add_term t₂ t₃
  constructor
  · refine (abs_add_le _ _).trans ?_
    linarith [t.1]
  · rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    linarith [t.2]

/-- The cube of an inverse denominator times `U² x y z`. -/
theorem cube_term (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hp : (x, y) ∈ feynTri) {g C : ℝ}
    (hg : |g| ≤ C) :
    |g * (U ^ 2 * (x * y * (1 - x - y)) *
      ((denA a' b' c' x y)⁻¹ * (denA a' b' c' x y)⁻¹ * (denA a' b' c' x y)⁻¹))| ≤
        C * majorant U q (x, y) ∧
    |g * (U ^ 2 * (x * y * (1 - x - y)) *
      ((denA a' b' c' x y)⁻¹ * (denA a' b' c' x y)⁻¹ * (denA a' b' c' x y)⁻¹)) -
      g * (U ^ 2 * (x * y * (1 - x - y)) *
        ((denA a b c x y)⁻¹ * (denA a b c x y)⁻¹ * (denA a b c x y)⁻¹))| ≤
        (ε + ε + ε) * (C * majorant U q (x, y)) := by
  obtain ⟨-, -, ⟨m, -, -⟩, -, -, -⟩ := products hp U
  obtain ⟨A, n⟩ := control_denA h hε hp
  refine (((A.near.mul A.near hε).mul A.near hε).scale (mul_nonneg (sq_nonneg U) m)).term
    (by positivity) ?_ hg
  rw [show ∀ m u : ℝ, m * (u * u * u) = m * u * (u * u) by intros; ring]
  exact (mul_le_of_le_one_left (mul_self_nonneg _) n).trans A.sq_le

/-- The seventh kind. -/
theorem loopR_bounds (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hp : (x, y) ∈ feynTri) :
    |U ^ 2 * loopR a' b' c' x y| ≤ 16 * majorant U q (x, y) ∧
      |U ^ 2 * loopR a' b' c' x y - U ^ 2 * loopR a b c x y| ≤
        ε * 48 * majorant U q (x, y) := by
  obtain ⟨⟨-, -, -, f₄, -⟩, ⟨g₁, -, -⟩, -⟩ := factors hp
  have t := cube_term h.swap_last hε hp (g := -64 * (y * (1 - y) * (1 - 2 * x))) (C := 16) (by
    have := abs_mul_le_left f₄ g₁
    exact abs_number_mul_le this (by norm_num))
  have e (a b c : ℝ) : U ^ 2 * loopR a b c x y = -64 * (y * (1 - y) * (1 - 2 * x)) *
      (U ^ 2 * (x * y * (1 - x - y)) *
        ((denA a c b x y)⁻¹ * (denA a c b x y)⁻¹ * (denA a c b x y)⁻¹)) := by
    rw [loopR]; ring
  rw [e, e]
  exact ⟨t.1, t.2.trans (le_of_eq (by ring))⟩

/-- The thirty-ninth kind. -/
theorem loopT_bounds (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hp : (x, y) ∈ feynTri) :
    |U ^ 2 * loopT a' b' c' x y| ≤ 32 * majorant U q (x, y) ∧
      |U ^ 2 * loopT a' b' c' x y - U ^ 2 * loopT a b c x y| ≤
        ε * 96 * majorant U q (x, y) := by
  obtain ⟨-, -, f⟩ := factors hp
  have t := cube_term h.swap_last hε hp
    (g := 64 * ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y)) (C := 32) (by
      exact abs_number_mul_le f (by norm_num))
  have e (a b c : ℝ) : U ^ 2 * loopT a b c x y =
      64 * ((2 * x - 1) * y ^ 2 + x * y * (2 * x - 3) + x * (1 - x) + y) *
      (U ^ 2 * (x * y * (1 - x - y)) *
        ((denA a c b x y)⁻¹ * (denA a c b x y)⁻¹ * (denA a c b x y)⁻¹)) := by
    rw [loopT]; ring
  rw [e, e]
  exact ⟨t.1, t.2.trans (le_of_eq (by ring))⟩

/-- The seventeenth kind. -/
theorem loopS_bounds (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hq : 0 ≤ q) (hqU : q ≤ U)
    (hp : (x, y) ∈ feynTri) : |U ^ 2 * loopS a' b' c' x y| ≤ 8 * majorant U q (x, y) ∧
      |U ^ 2 * loopS a' b' c' x y - U ^ 2 * loopS a b c x y| ≤
        ε * 24 * majorant U q (x, y) := by
  obtain ⟨⟨f₁, -, -, -, -⟩, ⟨g₁, g₂, -⟩, -⟩ := factors hp
  obtain ⟨-, ⟨m, -, -⟩, -, -, -, -⟩ := products hp U
  obtain ⟨A, -⟩ := control_denA h.swap_last.swap_first hε hp
  obtain ⟨B, n⟩ := control_denB h hε hq hqU hp
  have t := (((A.near.mul A.near hε).mul B.near hε).scale (mul_nonneg (sq_nonneg U) m)).term
    (K := majorant U q (x, y)) (by positivity) (by
      rw [show ∀ m u v : ℝ, m * (u * u * v) = m * v * (u * u) by intros; ring]
      exact (mul_le_of_le_one_left (mul_self_nonneg _) n).trans A.sq_le)
    (g := -32 * (x * y * (1 - 2 * x) * (1 - 2 * y))) (C := 8) (by
      have := abs_mul_le_left (abs_mul_le_left f₁ g₁) g₂
      exact abs_number_mul_le this (by norm_num))
  have e (a b c : ℝ) : U ^ 2 * loopS a b c x y = -32 * (x * y * (1 - 2 * x) * (1 - 2 * y)) *
      (U ^ 2 * (x * y) *
        ((denA c a b x y)⁻¹ * (denA c a b x y)⁻¹ * (denB a b x y)⁻¹)) := by
    rw [loopS]; ring
  rw [e, e]
  exact ⟨t.1, t.2.trans (le_of_eq (by ring))⟩

/-- The fifty-fourth kind. -/
theorem loopU_bounds (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hq : 0 ≤ q) (hqU : q ≤ U)
    (hp : (x, y) ∈ feynTri) : |U ^ 2 * loopU a' b' c' x y| ≤ 32 * majorant U q (x, y) ∧
      |U ^ 2 * loopU a' b' c' x y - U ^ 2 * loopU a b c x y| ≤
        ε * 96 * majorant U q (x, y) := by
  obtain ⟨-, ⟨g₁, g₂, g₃⟩, -⟩ := factors hp
  obtain ⟨-, -, ⟨m, -, -⟩, -, o, -⟩ := products hp U
  obtain ⟨A, n⟩ := control_denA h.swap_last.swap_first hε hp
  obtain ⟨B, n'⟩ := control_denB h hε hq hqU hp
  have hA := A.near.nonneg.trans A.near.le
  have hB := B.near.nonneg.trans B.near.le
  have n'' := (mul_le_mul_of_nonneg_right o hB).trans n'
  have g : |-16 * ((1 - 2 * x) * (1 - 2 * y) * (x - y))| ≤ 16 := by
    have := abs_mul_le_left (abs_mul_le_left g₁ g₂) g₃
    exact abs_number_mul_le this (by norm_num)
  have t₁ := (((A.near.mul A.near hε).mul B.near hε).scale (mul_nonneg (sq_nonneg U) m)).term
    (K := majorant U q (x, y)) (by positivity) (by
      rw [show ∀ m u v : ℝ, m * (u * u * v) = m * u * (u * v) by intros; ring]
      exact (mul_le_of_le_one_left (mul_nonneg hA hB) n).trans (A.mul_le B)) g
  have t₂ := (((A.near.mul B.near hε).mul B.near hε).scale (mul_nonneg (sq_nonneg U) m)).term
    (K := majorant U q (x, y)) (by positivity) (by
      rw [show ∀ m u v : ℝ, m * (u * v * v) = m * v * (u * v) by intros; ring]
      exact (mul_le_of_le_one_left (mul_nonneg hA hB) n'').trans (A.mul_le B)) g
  have e (a b c : ℝ) : U ^ 2 * loopU a b c x y =
      -16 * ((1 - 2 * x) * (1 - 2 * y) * (x - y)) * (U ^ 2 * (x * y * (1 - x - y)) *
        ((denA c a b x y)⁻¹ * (denA c a b x y)⁻¹ * (denB a b x y)⁻¹)) +
      -16 * ((1 - 2 * x) * (1 - 2 * y) * (x - y)) * (U ^ 2 * (x * y * (1 - x - y)) *
        ((denA c a b x y)⁻¹ * (denB a b x y)⁻¹ * (denB a b x y)⁻¹)) := by
    rw [loopU]; ring
  rw [e, e]
  have t := add_term t₁ t₂
  exact ⟨t.1.trans (le_of_eq (by ring)), t.2.trans (le_of_eq (by ring))⟩

/-! ### All twelve -/

/-- The factor `U²` of the last eight functions. -/
def loopScale (U : ℝ) (i : Fin 12) : ℝ := if (i : ℕ) < 4 then 1 else U ^ 2

/-- The bounds of the twelve integrands. -/
def loopSize : Fin 12 → ℝ := ![8, 8, 74, 74, 16, 16, 16, 8, 8, 32, 32, 32]

/-- The bounds of the relative changes. -/
def loopChange : Fin 12 → ℝ := ![16, 16, 84, 84, 48, 48, 48, 24, 24, 96, 96, 96]

theorem loopInt_bounds (h : Slots U q ε a b c a' b' c') (hε : 0 ≤ ε) (hε₃ : ε ≤ 3) (hq : 0 ≤ q)
    (hqU : q ≤ U) (hp : (x, y) ∈ feynTri) (i : Fin 12) :
    |loopScale U i * loopInt a' b' c' x y i| ≤ loopSize i * majorant U q (x, y) ∧
      |loopScale U i * loopInt a' b' c' x y i - loopScale U i * loopInt a b c x y i| ≤
        ε * loopChange i * majorant U q (x, y) := by
  fin_cases i
  · have := loopP_bounds h hε hq hqU hp
    simpa [loopScale, loopInt, loopSize, loopChange] using this
  · have := loopP_bounds h.swap_last hε hq hqU hp
    simpa [loopScale, loopInt, loopSize, loopChange] using this
  · have := loopQ_bounds h hε hε₃ hq hqU hp
    simpa [loopScale, loopInt, loopSize, loopChange] using this
  · have := loopQ_bounds h.swap_last hε hε₃ hq hqU hp
    simpa [loopScale, loopInt, loopSize, loopChange] using this
  · exact loopR_bounds h hε hp
  · exact loopR_bounds h.swap_last.swap_first hε hp
  · exact loopR_bounds h.swap_last hε hp
  · exact loopS_bounds h.swap_last.swap_first.swap_last hε hq hqU hp
  · exact loopS_bounds h hε hq hqU hp
  · exact loopT_bounds h hε hp
  · have t := loopU_bounds h.swap_last hε hq hqU hp
    change |U ^ 2 * -loopU a' c' b' x y| ≤ _ ∧
      |U ^ 2 * -loopU a' c' b' x y - U ^ 2 * -loopU a c b x y| ≤ _
    rw [mul_neg, mul_neg, abs_neg, neg_sub_neg, abs_sub_comm]
    exact t
  · exact loopU_bounds h hε hq hqU hp

end QED.FourLoop.SetFourA.Num.Tail

end
