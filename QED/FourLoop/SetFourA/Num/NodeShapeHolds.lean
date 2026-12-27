/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeRows
public import QED.FourLoop.SetFourA.Num.NodeShape
public import QED.FourLoop.SetFourA.Num.NodeSide
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The meaning of the numbers of a shape

`shapeParts_yields`: unless it fails, `shapeParts` hands to its continuation a record of the type
`Shape` in which every number encloses what its name says (`Shape.Holds`). The proof follows the
steps of the computation: the basic numbers (`baseOf_yields`), the factors of the table
(`factors_yields`), and the three angles (`angleOf_yields`).
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeShape
open Eval NodeSpan NodeParts NodeTable NodeForm NodeDilog NodeSide Set

variable {D : ℕ} {r y w : ℝ}

/-! ### The basic numbers -/

/-- The meaning of the basic numbers. -/
structure Base.Holds (D : ℕ) (b : Base) (r w : ℝ) : Prop where
  r_in : b.r.Holds D r
  c_in : b.c.Holds D (1 + r * w)
  h_in : b.h.Holds D (w * (2 + r * w))
  area_in : b.area.Holds D (areaFactor r w)
  root_in : b.root.Holds D √(areaFactor r w)
  ir_in : b.ir.Holds D (1 / r)
  ic_in : b.ic.Holds D (1 / (1 + r * w))
  ig_in : b.ig.Holds D (1 / √(areaFactor r w))

theorem baseOf_yields {rs ys : Span} (hr : r ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (h₁ : rs.Holds D r)
    (h₂ : ys.Holds D y) : Yields (fun b => b.Holds D r (1 - y ^ 2)) (baseOf D rs ys) :=
  fun k hk => by
  obtain ⟨hr₀, hr₁⟩ := hr
  obtain ⟨hy₀, hy₁⟩ := hy
  have hy₂ : y * y < 1 := by nlinarith
  have hw₀ : 0 < 1 - y * y := by linarith
  have hrw : 0 < r * (1 - y * y) := mul_pos hr₀ hw₀
  unfold baseOf at hk ⊢
  simp only [bind_eq] at hk ⊢
  have o := Span.one_holds D
  have m := h₂.mul h₂
  have w := o.sub m hy₂.le
  have c := o.add (h₁.mul w)
  have e := o.add c
  have h := w.mul e
  have f := ((o.times 2).sub m (by push_cast; linarith)).mul ((e.mul e).sub (h₁.mul h₁)
    (by nlinarith))
  have g₁ := f.root
  have g := h₂.mul g₁
  have δ := m.mul f
  have hc : 0 < 1 + r * (1 - y * y) := by linarith
  have e₁ : 1 - y ^ 2 = 1 - y * y := by ring
  have e₂ : y * y * ((((2 : ℕ) : ℝ) * 1 - y * y) * ((1 + (1 + r * (1 - y * y))) *
      (1 + (1 + r * (1 - y * y))) - r * r)) = areaFactor r (1 - y * y) := by
    rw [areaFactor]; push_cast; ring
  have e₃ : y * √((((2 : ℕ) : ℝ) * 1 - y * y) * ((1 + (1 + r * (1 - y * y))) *
      (1 + (1 + r * (1 - y * y))) - r * r)) = √(areaFactor r (1 - y * y)) := by
    rw [← e₂, Real.sqrt_mul (mul_self_nonneg y), Real.sqrt_mul_self hy₀.le]
  rw [e₂] at δ
  rw [e₃] at g
  obtain ⟨ir, hir, q₁⟩ := quotient_gives o h₁ _ hk
  rw [q₁] at hk ⊢
  obtain ⟨ic, hic, q₂⟩ := quotient_gives o c _ hk
  rw [q₂] at hk ⊢
  obtain ⟨ig, hig, q₃⟩ := quotient_gives o g _ hk
  rw [q₃] at hk ⊢
  rw [e₁]
  refine ⟨_, ⟨h₁, c, ?_, δ, g, hir, hic, hig⟩, rfl⟩
  have e₄ : 1 + (1 + r * (1 - y * y)) = 2 + r * (1 - y * y) := by ring
  rwa [e₄] at h

/-! ### The factors of the table -/

/-- The factor of the row `i`, with the common factor of the shape. -/
noncomputable def rowValue (r w : ℝ) (i : ℕ) : ℝ :=
  1 / (r * (1 + r * w) * areaFactor r w * √(areaFactor r w)) * rowFactor r w (Fin.ofNat 6 i)

/-- The factor of the column `j`. -/
noncomputable def columnValue (r w : ℝ) (j : ℕ) : ℝ := columnFactor r w (Fin.ofNat 5 j)

theorem columnSpans_yields {b : Base} (h : b.Holds D r w) : Yields (fun l : List Span =>
    l.length = 5 ∧ ∀ j < 5, (l.getD j ⟨0, 0⟩).Holds D (columnValue r w j)) (columnSpans D b) :=
  fun k _ => by
  have ir₂ := h.ir_in.mul h.ir_in
  have ic₂ := h.ic_in.mul h.ic_in
  have b₀ := (h.ir_in.mul h.ig_in).times 2
  have b₁ := ir₂.mul ir₂
  have b₃ := ic₂.mul ic₂
  have b₄ := ir₂.mul ic₂
  unfold columnSpans
  simp only [bind_eq]
  refine ⟨_, ⟨rfl, fun j hj => ?_⟩, rfl⟩
  interval_cases j
  · refine Eq.mp (congrArg _ ?_) b₀
    change _ = 2 / (r * √(areaFactor r w))
    rw [Nat.cast_ofNat, one_div_mul_one_div, mul_one_div]
  · refine Eq.mp (congrArg _ ?_) b₁
    change _ = 1 / r ^ 4
    ring
  · refine Eq.mp (congrArg _ ?_) (Span.one_holds D)
    change _ = 1 / (1 : ℝ) ^ 4
    norm_num
  · refine Eq.mp (congrArg _ ?_) b₃
    change _ = 1 / (1 + r * w) ^ 4
    simp only [one_div, ← inv_pow]; ring
  · refine Eq.mp (congrArg _ ?_) b₄
    change _ = 1 / (r * (1 + r * w)) ^ 2
    simp only [one_div, ← inv_pow, mul_inv]; ring

theorem rowSpans_yields {b : Base} (h : b.Holds D r w) (hδ : 0 < areaFactor r w) :
    Yields (fun l : List Span => l.length = 6 ∧
      ∀ i < 6, (l.getD i ⟨0, 0⟩).Holds D (rowValue r w i)) (rowSpans D b) := fun k _ => by
  have ir₂ := h.ir_in.mul h.ir_in
  have ic₂ := h.ic_in.mul h.ic_in
  have a := (h.ir_in.mul h.ic_in).mul ((h.ig_in.mul h.ig_in).mul h.ig_in)
  have a₀ := a.mul ir₂
  have a₂ := a.mul ic₂
  have a₄ := a₀.mul ic₂
  have hg : √(areaFactor r w) * √(areaFactor r w) = areaFactor r w := Real.mul_self_sqrt hδ.le
  have e : 1 / (r * (1 + r * w) * areaFactor r w * √(areaFactor r w)) =
      1 / r * (1 / (1 + r * w)) * (1 / √(areaFactor r w) * (1 / √(areaFactor r w)) *
        (1 / √(areaFactor r w))) := by
    conv_lhs => rw [← hg]
    simp only [one_div, mul_inv, Real.sqrt_mul_self (Real.sqrt_nonneg _)]
    ring
  unfold rowSpans
  simp only [bind_eq]
  refine ⟨_, ⟨rfl, fun i hi => ?_⟩, rfl⟩
  interval_cases i
  · refine Eq.mp (congrArg _ ?_) a₀
    change _ = _ * (1 / r ^ 2)
    rw [e]; simp only [one_div, ← inv_pow]; ring
  · refine Eq.mp (congrArg _ ?_) a
    change _ = _ * (1 / (1 : ℝ) ^ 2)
    rw [e]; ring
  · refine Eq.mp (congrArg _ ?_) a₂
    change _ = _ * (1 / (1 + r * w) ^ 2)
    rw [e]; simp only [one_div, ← inv_pow]; ring
  · refine Eq.mp (congrArg _ ?_) a₂
    change _ = _ * (1 / (1 * (1 + r * w)) ^ 2)
    rw [e, one_mul]; simp only [one_div, ← inv_pow]; ring
  · refine Eq.mp (congrArg _ ?_) a₄
    change _ = _ * (1 / ((1 + r * w) * r) ^ 2)
    rw [e]; simp only [one_div, ← inv_pow, mul_inv]; ring
  · refine Eq.mp (congrArg _ ?_) a₀
    change _ = _ * (1 / (r * 1) ^ 2)
    rw [e, mul_one]; simp only [one_div, ← inv_pow]; ring

theorem holds_scale {P n : ℕ} {s : Span} {x : ℝ} (h : s.Holds P x) :
    (s.drop n).Holds P (x / 2 ^ n) := by
  have h' : s.Holds (P + n) (x / 2 ^ n) := by
    have e (a : ℕ) : scaled (P + n) a = scaled P a / 2 ^ n := by
      rw [scaled, scaled, pow_add, div_div]
    have hn := two_pos n
    exact ⟨by rw [e]; exact (div_le_div_iff_of_pos_right hn).mpr h.lower,
      by rw [e]; exact (div_le_div_iff_of_pos_right hn).mpr h.upper⟩
  exact h'.drop

theorem rowFactors_yields {n z : ℕ} {a : Span} {α : ℝ} (ha : a.Holds D α) :
    ∀ (l : List Span) {β : ℕ → ℝ}, (∀ j < l.length, (l.getD j ⟨0, 0⟩).Holds D (β j)) →
      Yields (fun m : List Span => m.length = l.length ∧ (∀ s ∈ m, s.hi < 2 ^ z) ∧
        ∀ j < l.length, (m.getD j ⟨0, 0⟩).Holds D (α * β j / 2 ^ n)) (rowFactors D n z a l)
  | [], _, _ => fun k _ => ⟨[], ⟨rfl, by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, rfl⟩
  | b :: l, β, hl => fun k hk => by
    have e : rowFactors D n z a (b :: l) k = bind ((a.mul D b).drop n) fun q =>
      guard (Nat.blt q.hi (Nat.pow 2 z)) <| rowFactors D n z a l fun l => k (q :: l) := rfl
    rw [e, bind_eq] at hk ⊢
    obtain ⟨h₁, h₂⟩ := guard_ne hk
    rw [h₂] at hk ⊢
    obtain ⟨m, ⟨h₃, h₄, h₅⟩, h₆⟩ := rowFactors_yields ha l (β := fun j => β (j + 1))
      (fun j hj => by simpa using hl (j + 1) (Nat.succ_lt_succ hj)) _ hk
    refine ⟨_ :: m, ⟨by rw [List.length_cons, h₃, List.length_cons], fun s hs => ?_,
      fun j hj => ?_⟩, h₆⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact Nat.le_of_ble_eq_true h₁
      · exact h₄ s hs
    · rcases j with _ | j
      · exact holds_scale (ha.mul (hl 0 (Nat.succ_pos _)))
      · simpa using h₅ j (Nat.lt_of_succ_lt_succ hj)

theorem factors_yields {n z : ℕ} {cols : List Span} {β : ℕ → ℝ} (hc : cols.length = 5)
    (hcols : ∀ j < 5, (cols.getD j ⟨0, 0⟩).Holds D (β j)) :
    ∀ (rows : List Span) {α : ℕ → ℝ}, (∀ i < rows.length, (rows.getD i ⟨0, 0⟩).Holds D (α i)) →
      Yields (fun Ks : List (List Span) => Ks.length = rows.length ∧
        (∀ K ∈ Ks, K.length = 5 ∧ ∀ s ∈ K, s.hi < 2 ^ z) ∧ ∀ i < rows.length, ∀ j < 5,
          ((Ks.getD i []).getD j ⟨0, 0⟩).Holds D (α i * β j / 2 ^ n)) (factors D n z cols rows)
  | [], _, _ => fun k _ => ⟨[], ⟨rfl, by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩, rfl⟩
  | a :: rows, α, hl => fun k hk => by
    have e : factors D n z cols (a :: rows) k = rowFactors D n z a cols fun l =>
      factors D n z cols rows fun m => k (l :: m) := rfl
    rw [e] at hk ⊢
    obtain ⟨K, ⟨h₁, h₂, h₃⟩, h₄⟩ := rowFactors_yields (n := n) (z := z)
      (a := a) (α := α 0) (by simpa using hl 0 (Nat.succ_pos _)) cols
      (fun j hj => hcols j (hc ▸ hj)) _ hk
    rw [h₄] at hk ⊢
    obtain ⟨Ks, ⟨h₅, h₆, h₇⟩, h₈⟩ := factors_yields hc hcols rows (α := fun i => α (i + 1))
      (fun j hj => by simpa using hl (j + 1) (Nat.succ_lt_succ hj)) _ hk
    refine ⟨K :: Ks, ⟨by rw [List.length_cons, h₅, List.length_cons], fun K' hK => ?_,
      fun i hi j hj => ?_⟩, h₈⟩
    · rcases List.mem_cons.mp hK with rfl | hK
      · exact ⟨h₁.trans hc, h₂⟩
      · exact h₆ K' hK
    · rcases i with _ | i
      · simpa using h₃ j (hc.symm ▸ hj)
      · simpa using h₇ i (Nat.lt_of_succ_lt_succ hi) j hj

/-! ### The angles -/

theorem reduced_eq {t : ℝ} {obtuse : Bool}
    (h : if obtuse then t < 0 else 0 < t) :
    reduced obtuse (Real.arccos t) = 2 * Real.arccos |t| ∧ 0 < |t| := by
  cases obtuse
  · have h' : 0 < t := h
    rw [abs_of_pos h']
    exact ⟨rfl, h'⟩
  · have h' : t < 0 := h
    rw [abs_of_neg h', Real.arccos_neg]
    refine ⟨?_, neg_pos.mpr h'⟩
    change 2 * Real.pi - 2 * Real.arccos t = _
    ring

theorem angleOf_yields {C : Constants} (hC : C.Valid) (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1)
    (i : Fin 3) {obtuse : Bool} (ho : if obtuse then shapeCos r w i < 0 else 0 < shapeCos r w i)
    {s c q : Span} (hs : s.Holds C.bits √(1 - shapeCos r w i ^ 2))
    (hc : c.Holds C.bits |shapeCos r w i|)
    (hq : q.Holds C.bits (2 * (ratioLen r w (i + 1) * ratioLen r w (i + 2)) ^ 2 /
      (r * √(areaFactor r w)))) :
    Yields (fun a => a.Holds C.bits r w i) (angleOf C obtuse s c q) := fun k hk => by
  have hsin : 0 < 1 - shapeCos r w i ^ 2 := by
    rw [sine_eq hr hw i]
    have h₁ := ratioLen_pos hr hw (i + 1)
    have h₂ := ratioLen_pos hr hw (i + 2)
    have h₃ := Real.sqrt_pos.mpr (areaFactor_pos hr hw)
    have h₄ := hr.1
    positivity
  have hred : reduced obtuse (shapeAngle r w i) = 2 * Real.arccos |shapeCos r w i| ∧
    0 < |shapeCos r w i| := reduced_eq ho
  obtain ⟨hθ, ha₀⟩ := hred
  have hsq : shapeCos r w i ^ 2 = |shapeCos r w i| ^ 2 := (sq_abs _).symm
  rw [hsq] at hs hsin
  have hs' := hs
  have hc' := hc
  generalize hv : |shapeCos r w i| = a at *
  have ha₁ : a < 1 := by nlinarith
  have hβ : Real.arccos a = Real.arctan (√(1 - a ^ 2) / a) := Real.arccos_eq_arctan ha₀
  have hβ₀ : 0 < Real.arccos a := Real.arccos_pos.mpr ha₁
  have hβ₁ : Real.arccos a < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr ha₀
  have hsinβ : Real.sin (Real.arccos a) = √(1 - a ^ 2) := Real.sin_arccos a
  have hcosβ : Real.cos (Real.arccos a) = a := Real.cos_arccos (by linarith) ha₁.le
  have hs₀ : √(1 - a ^ 2) * √(1 - a ^ 2) = 1 - a ^ 2 := Real.mul_self_sqrt hsin.le
  have hsin₂ : Real.sin (2 * Real.arccos a) = 2 * (√(1 - a ^ 2) * a) := by
    rw [Real.sin_two_mul, hsinβ, hcosβ]; ring
  have hcos₂ : Real.cos (2 * Real.arccos a) = a * a - √(1 - a ^ 2) * √(1 - a ^ 2) := by
    rw [Real.cos_two_mul, hcosβ, hs₀]; ring
  unfold angleOf at hk ⊢
  obtain ⟨β, h₁, e₁⟩ := arctangent_gives hC.table hs hc _ hk
  rw [e₁] at hk ⊢
  simp only [bind_eq] at hk ⊢
  rw [← hβ] at h₁
  have hθs := h₁.times 2
  have hsn := (hs.mul hc).times 2
  have hc₂ := hc.mul hc
  have hs₂ := hs.mul hs
  rw [Nat.cast_ofNat] at hθs hsn
  rw [← hsin₂] at hsn
  have hone : (⟨0, 0⟩ : Span).Holds C.bits (-Real.log 1) := by
    rw [Real.log_one, neg_zero]
    exact ⟨by simp [scaled], by simp [scaled]⟩
  have hrange : 0 < 2 * Real.arccos a ∧ 2 * Real.arccos a < Real.pi := by
    constructor <;> linarith
  cases hb : Nat.ble (s.mul C.bits s).hi (c.mul C.bits c).lo
  · rw [hb] at hk
    obtain ⟨h₂, h₃⟩ := guard_ne hk
    have h₄ := Nat.le_of_ble_eq_true h₂
    have h₅ : a * a ≤ √(1 - a ^ 2) * √(1 - a ^ 2) :=
      hc₂.upper.trans ((scaled_mono h₄).trans hs₂.lower)
    have h₆ : Real.cos (2 * Real.arccos a) ≤ 0 := by rw [hcos₂]; linarith
    have hcs := hs₂.sub hc₂ h₅
    have e₂ : √(1 - a ^ 2) * √(1 - a ^ 2) - a * a = |Real.cos (2 * Real.arccos a)| := by
      rw [abs_of_nonpos h₆, hcos₂]; ring
    rw [e₂] at hcs
    change guard _ _ ≠ 0 at hk
    change ∃ a, _ ∧ guard _ _ = _
    rw [h₃] at hk ⊢
    obtain ⟨g, h₇, h₈⟩ := dilogSpan_gives hC (negative := true) hrange.1 hrange.2 one_pos le_rfl
      (Span.one_holds _) hone hθs hsn hcs h₆ _ hk
    refine ⟨_, ⟨ho, by rw [hsq]; exact hs', by rw [hv]; exact hc', ?_, ?_, ?_, ?_, ?_, hq, ?_⟩,
      h₈⟩ <;> rw [hθ]
    · exact hrange
    · exact hθs
    · exact hsn
    · exact h₆
    · exact hcs
    · exact h₇
  · rw [hb] at hk
    have h₄ := Nat.le_of_ble_eq_true hb
    have h₅ : √(1 - a ^ 2) * √(1 - a ^ 2) ≤ a * a :=
      hs₂.upper.trans ((scaled_mono h₄).trans hc₂.lower)
    have h₆ : 0 ≤ Real.cos (2 * Real.arccos a) := by rw [hcos₂]; linarith
    have hcs := hc₂.sub hs₂ h₅
    rw [← hcos₂] at hcs
    nth_rw 1 [← abs_of_nonneg h₆] at hcs
    obtain ⟨g, h₇, h₈⟩ := dilogSpan_gives hC (negative := false) hrange.1 hrange.2 one_pos le_rfl
      (Span.one_holds _) hone hθs hsn hcs h₆ _ hk
    refine ⟨_, ⟨ho, by rw [hsq]; exact hs', by rw [hv]; exact hc', ?_, ?_, ?_, ?_, ?_, hq, ?_⟩,
      h₈⟩ <;> rw [hθ]
    · exact hrange
    · exact hθs
    · exact hsn
    · exact h₆
    · exact hcs
    · exact h₇

theorem sine_value (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1) (i : Fin 3) :
    √(1 - shapeCos r w i ^ 2) =
      r * √(areaFactor r w) / (2 * (ratioLen r w (i + 1) * ratioLen r w (i + 2))) := by
  have h₁ := ratioLen_pos hr hw (i + 1)
  have h₂ := ratioLen_pos hr hw (i + 2)
  have h₃ := hr.1
  rw [sine_eq hr hw i, Real.sqrt_sq (by positivity)]

/-- A number with fewer binary places. -/
theorem holds_drop {P : ℕ} (hP : P ≤ D) {s : Span} {x : ℝ} (h : s.Holds D x) :
    (s.drop (D - P)).Holds P x := by
  rw [← Nat.add_sub_cancel' hP] at h
  exact h.drop

theorem angleZero_yields {C : Constants} (hC : C.Valid) (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1)
    (hP : C.bits ≤ D) {b : Base} (h : b.Holds D r w) :
    Yields (fun a => a.Holds C.bits r w 0) (angleZero C D b) := fun k hk => by
  obtain ⟨hr₀, hr₁⟩ := hr
  have hc : 0 < 1 + r * w := by nlinarith [mul_pos hr₀ hw.1]
  have hc₁ : 1 < 1 + r * w := by nlinarith [mul_pos hr₀ hw.1]
  have hg := Real.sqrt_pos.mpr (areaFactor_pos ⟨hr₀, hr₁⟩ hw)
  unfold angleZero at hk ⊢
  simp only [bind_eq, force_eq] at hk ⊢
  have c₂ := h.c_in.mul h.c_in
  have hs := holds_drop hP (((h.root_in.mul h.ic_in).mul h.r_in).part two_pos)
  have hcos := holds_drop hP (((((Span.one_holds D).add c₂).sub (h.r_in.mul h.r_in)
    (by nlinarith)).mul h.ic_in).part two_pos)
  have hq := holds_drop hP (((c₂.mul h.ir_in).mul h.ig_in).times 2)
  have e : shapeCos r w 0 = (1 ^ 2 + (1 + r * w) ^ 2 - r ^ 2) / (2 * 1 * (1 + r * w)) := rfl
  have h₀ : 0 < shapeCos r w 0 := by
    rw [e]
    exact div_pos (by nlinarith) (by positivity)
  refine angleOf_yields hC ⟨hr₀, hr₁⟩ hw 0 (obtuse := false) h₀ ?_ ?_ ?_ k hk
  · rw [sine_value ⟨hr₀, hr₁⟩ hw]
    refine Eq.mp (congrArg _ ?_) hs
    change _ = r * √(areaFactor r w) / (2 * (1 * (1 + r * w)))
    push_cast; field_simp
  · rw [abs_of_pos h₀, e]
    refine Eq.mp (congrArg _ ?_) hcos
    push_cast; field_simp
  · refine Eq.mp (congrArg _ ?_) hq
    change _ = 2 * (1 * (1 + r * w)) ^ 2 / (r * √(areaFactor r w))
    push_cast; field_simp

theorem angleOne_yields {C : Constants} (hC : C.Valid) (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1)
    (hP : C.bits ≤ D) {b : Base} (h : b.Holds D r w) :
    Yields (fun a => a.Holds C.bits r w 1) (angleOne C D b) := fun k hk => by
  obtain ⟨hr₀, hr₁⟩ := hr
  have hrw := mul_pos hr₀ hw.1
  have hc : 0 < 1 + r * w := by linarith
  have hg := Real.sqrt_pos.mpr (areaFactor_pos ⟨hr₀, hr₁⟩ hw)
  unfold angleOne at hk ⊢
  simp only [bind_eq, force_eq] at hk ⊢
  have c₂ := h.c_in.mul h.c_in
  have hs := holds_drop hP ((h.root_in.mul h.ic_in).part two_pos)
  have hcos := holds_drop hP (((h.r_in.add h.h_in).mul h.ic_in).part two_pos)
  have hq := holds_drop hP (((c₂.mul h.r_in).mul h.ig_in).times 2)
  have e : shapeCos r w 1 = ((1 + r * w) ^ 2 + r ^ 2 - 1 ^ 2) / (2 * (1 + r * w) * r) := rfl
  have h₀ : 0 < shapeCos r w 1 := by
    rw [e]
    exact div_pos (by nlinarith) (by positivity)
  refine angleOf_yields hC ⟨hr₀, hr₁⟩ hw 1 (obtuse := false) h₀ ?_ ?_ ?_ k hk
  · rw [sine_value ⟨hr₀, hr₁⟩ hw]
    refine Eq.mp (congrArg _ ?_) hs
    change _ = r * √(areaFactor r w) / (2 * ((1 + r * w) * r))
    push_cast; field_simp
  · rw [abs_of_pos h₀, e]
    refine Eq.mp (congrArg _ ?_) hcos
    push_cast; field_simp; ring
  · refine Eq.mp (congrArg _ ?_) hq
    change _ = 2 * ((1 + r * w) * r) ^ 2 / (r * √(areaFactor r w))
    push_cast; field_simp

theorem angleTwo_yields {C : Constants} (hC : C.Valid) (hr : r ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1)
    (hP : C.bits ≤ D) {b : Base} (h : b.Holds D r w) :
    Yields (fun a => a.Holds C.bits r w 2) (angleTwo C D b) := fun k hk => by
  obtain ⟨hr₀, hr₁⟩ := hr
  have hg := Real.sqrt_pos.mpr (areaFactor_pos ⟨hr₀, hr₁⟩ hw)
  unfold angleTwo at hk ⊢
  simp only [bind_eq, force_eq] at hk ⊢
  have hs := holds_drop hP (h.root_in.part two_pos)
  have hq := holds_drop hP ((h.r_in.mul h.ig_in).times 2)
  have e : shapeCos r w 2 = (r - w * (2 + r * w)) / 2 := by
    change (r ^ 2 + 1 ^ 2 - (1 + r * w) ^ 2) / (2 * r * 1) = _
    field_simp
    ring
  have hs' : ((b.root.part 2).drop (D - C.bits)).Holds C.bits √(1 - shapeCos r w 2 ^ 2) := by
    rw [sine_value ⟨hr₀, hr₁⟩ hw]
    refine Eq.mp (congrArg _ ?_) hs
    change _ = r * √(areaFactor r w) / (2 * (r * 1))
    push_cast; field_simp
  have hq' : (((b.r.mul D b.ig).times 2).drop (D - C.bits)).Holds C.bits
      (2 * (ratioLen r w (2 + 1) * ratioLen r w (2 + 2)) ^ 2 / (r * √(areaFactor r w))) := by
    refine Eq.mp (congrArg _ ?_) hq
    change _ = 2 * (r * 1) ^ 2 / (r * √(areaFactor r w))
    push_cast; field_simp
  have hlt {s t : Span} {x y : ℝ} (h₁ : s.Holds D x) (h₂ : t.Holds D y)
      (h₃ : Nat.blt s.hi t.lo = true) : x < y := by
    have h₄ : s.hi < t.lo := Nat.le_of_ble_eq_true h₃
    have h₅ : (s.hi : ℝ) < t.lo := by exact_mod_cast h₄
    exact h₁.upper.trans_lt (((div_lt_div_iff_of_pos_right (two_pos D)).mpr h₅).trans_le h₂.lower)
  cases hb : Nat.blt b.h.hi b.r.lo
  · rw [hb] at hk
    obtain ⟨h₁, h₂⟩ := guard_ne hk
    have h₃ := hlt h.r_in h.h_in h₁
    have h₀ : shapeCos r w 2 < 0 := by rw [e]; linarith
    change guard _ _ ≠ 0 at hk
    change ∃ a, _ ∧ guard _ _ = _
    rw [h₂] at hk ⊢
    refine angleOf_yields hC ⟨hr₀, hr₁⟩ hw 2 (obtuse := true) h₀ hs' ?_ hq' k hk
    rw [abs_of_neg h₀, e]
    refine Eq.mp (congrArg _ ?_) (holds_drop hP ((h.h_in.sub h.r_in h₃.le).part two_pos))
    push_cast; ring
  · rw [hb] at hk
    have h₃ := hlt h.h_in h.r_in hb
    have h₀ : 0 < shapeCos r w 2 := by rw [e]; linarith
    refine angleOf_yields hC ⟨hr₀, hr₁⟩ hw 2 (obtuse := false) h₀ hs' ?_ hq' k hk
    rw [abs_of_pos h₀, e]
    exact holds_drop hP ((h.r_in.sub h.h_in h₃.le).part two_pos)

/-! ### The shape -/

/-- The factor of the place `m` in the row `i` of the table. -/
noncomputable def tableFactorAt (n : ℕ) (r w : ℝ) (i m : ℕ) : ℝ :=
  rowValue r w i * columnValue r w (m / 5) / 2 ^ n

/-- The meaning of the numbers of a shape, where the table is divided by `2 ^ n`. -/
structure Shape.Holds (P W n : ℕ) (H : Shape) (r w : ℝ) : Prop where
  length_in : H.rows.length = 6
  rows_in : ∀ i < 6, ∃ R R' : Row,
    R.Holds P W (fun m => tableFactorAt n r w i m *
      max (laneValue r (w * (2 + r * w)) (25 * i + m)) 0) ∧
    R'.Holds P W (fun m => tableFactorAt n r w i m *
      max (-laneValue r (w * (2 + r * w)) (25 * i + m)) 0) ∧
    H.rows.getD i ⟨0, 0⟩ = ⟨R.lo + R'.lo * 2 ^ (25 * W), R.hi + R'.hi * 2 ^ (25 * W)⟩
  a₀_in : H.a₀.Holds P r w 0
  a₁_in : H.a₁.Holds P r w 1
  a₂_in : H.a₂.Holds P r w 2
  d₀_in : H.d₀.Holds P (ratioLen r w 0)
  d₁_in : H.d₁.Holds P (ratioLen r w 1)
  d₂_in : H.d₂.Holds P (ratioLen r w 2)
  square_in : H.square.Holds P ((1 + r * w) ^ 2)
  area_in : H.area.Holds P (areaFactor r w)

/-- **The numbers of one shape.** -/
theorem shapeParts_yields {C : Constants} (hC : C.Valid) {B W n : ℕ} {L : List Layer}
    {rs ys : Span} (hr : r ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (h₁ : rs.Holds D r) (h₂ : ys.Holds D y)
    (hL : LayersHold D W r L) : Yields (fun H => H.Holds C.bits W n r (1 - y ^ 2))
      (shapeParts C D B W n L rs ys) := fun k hk => by
  have hw : 1 - y ^ 2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hy₀, hy₁⟩ := hy
    constructor <;> nlinarith
  unfold shapeParts at hk ⊢
  obtain ⟨h₃, h₄⟩ := guard_ne hk
  rw [h₄, force_eq] at hk ⊢
  have hP : C.bits ≤ D := Nat.le_of_ble_eq_true h₃
  obtain ⟨b, hb, e₁⟩ := baseOf_yields hr hy h₁ h₂ _ hk
  rw [e₁] at hk ⊢
  obtain ⟨cols, ⟨hc₁, hc₂⟩, e₂⟩ := columnSpans_yields hb _ hk
  rw [e₂] at hk ⊢
  obtain ⟨rows, ⟨hr₁, hr₂⟩, e₃⟩ := rowSpans_yields hb (areaFactor_pos hr hw) _ hk
  rw [e₃] at hk ⊢
  obtain ⟨Ks, ⟨hK₁, hK₂, hK₃⟩, e₄⟩ := factors_yields hc₁ hc₂ rows
    (fun i hi => hr₂ i (hr₁ ▸ hi)) _ hk
  rw [e₄] at hk ⊢
  have hη : (1 - y ^ 2) * (2 + r * (1 - y ^ 2)) ≤ 3 := by
    obtain ⟨hw₀, hw₁⟩ := hw
    have := mul_lt_mul'' hr.2 hw₁ hr.1.le hw₀.le
    nlinarith
  obtain ⟨R, ⟨hR₁, hR₂⟩, e₅⟩ := tableRows_yields hL hr.1.le hr.2.le hb.h_in hη (hK₁.trans hr₁)
    hK₂ (fun i hi j hj => hK₃ i (hr₁.symm ▸ hi) j hj) _ hk
  rw [e₅] at hk ⊢
  obtain ⟨A₀, hA₀, e₆⟩ := angleZero_yields hC hr hw hP hb _ hk
  rw [e₆] at hk ⊢
  obtain ⟨A₁, hA₁, e₇⟩ := angleOne_yields hC hr hw hP hb _ hk
  rw [e₇] at hk ⊢
  obtain ⟨A₂, hA₂, e₈⟩ := angleTwo_yields hC hr hw hP hb _ hk
  rw [e₈] at hk ⊢
  simp only [bind_eq] at hk ⊢
  have hsq := holds_drop hP (hb.c_in.mul hb.c_in)
  rw [← sq] at hsq
  refine ⟨_, ?_, rfl⟩
  exact ⟨hR₁, by simpa only [tableFactorAt] using hR₂, hA₀, hA₁, hA₂, holds_drop hP hb.r_in,
    Span.one_holds _, holds_drop hP hb.c_in, hsq, holds_drop hP hb.area_in⟩

end QED.FourLoop.SetFourA.Num.NodeShape
end
