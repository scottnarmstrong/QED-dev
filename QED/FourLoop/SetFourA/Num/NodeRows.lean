/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeLayers
import Mathlib.Data.List.GetD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rows of the table

`tableRows_yields`: unless it fails, `tableRows` hands six packed rows to its continuation. The
digit `m` of the row `i` encloses the factor of the row and column times the polynomial with the
number `25 i + m`, separately for the positive and for the negative values.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeTable
open Eval Finset NodeSpan NodeParts

variable {P D B W : ℕ}

/-! ### One row -/

theorem rowDigits_eq {x : ℕ → ℕ} (hx : ∀ i < 150, x i < 2 ^ W) (g : Span → ℕ) :
    ∀ (l : List Span) (t a : ℕ), l.length ≤ t + 1 → t < 30 →
      rowDigits (5 * W) (packFun W x 150) g l (5 * W * t) a = 2 ^ (W * (5 * l.length)) * a +
        packFun W (fun u => x (5 * (t + 1 - l.length) + u) *
          g (l.getD (l.length - 1 - u / 5) ⟨0, 0⟩)) (5 * l.length)
  | [], t, a, _, _ => by simp [rowDigits, packFun]
  | K :: l, t, a, ht, ht' => by
    have e : rowDigits (5 * W) (packFun W x 150) g (K :: l) (5 * W * t) a =
      force (Nat.add (Nat.shiftLeft a (5 * W)) (Nat.mul (Nat.mod (Nat.shiftRight (packFun W x 150)
        (5 * W * t)) (Nat.pow 2 (5 * W))) (g K))) fun a =>
          rowDigits (5 * W) (packFun W x 150) g l (Nat.sub (5 * W * t) (5 * W)) a := rfl
    have e₁ := group_packFun hx (a := 5 * t) (c := 5) (by omega)
    rw [show W * (5 * t) = 5 * W * t by ring, show W * 5 = 5 * W by ring] at e₁
    have hl : (K :: l).length = l.length + 1 := rfl
    rw [e, force_eq, e₁, left_eq]
    change rowDigits (5 * W) (packFun W x 150) g l (5 * W * t - 5 * W)
      (a * 2 ^ (5 * W) + packFun W (fun i => x (5 * t + i)) 5 * g K) = _
    have ih : rowDigits (5 * W) (packFun W x 150) g l (5 * W * t - 5 * W)
        (a * 2 ^ (5 * W) + packFun W (fun i => x (5 * t + i)) 5 * g K) =
          2 ^ (W * (5 * l.length)) *
            (a * 2 ^ (5 * W) + packFun W (fun i => x (5 * t + i)) 5 * g K) +
              packFun W (fun u => x (5 * (t - l.length) + u) *
                g (l.getD (l.length - 1 - u / 5) ⟨0, 0⟩)) (5 * l.length) := by
      rcases l with _ | ⟨K', l⟩
      · simp [rowDigits, packFun]
      · have h₁ : 1 ≤ t := by rw [hl, List.length_cons] at ht; omega
        have h₂ := rowDigits_eq hx g (K' :: l) (t - 1)
          (a * 2 ^ (5 * W) + packFun W (fun i => x (5 * t + i)) 5 * g K)
          (by rw [hl] at ht; omega) (by omega)
        rwa [Nat.mul_sub, mul_one, Nat.sub_add_cancel h₁] at h₂
    rw [ih, hl, Nat.mul_succ 5, packFun_split W _ (5 * l.length) 5, packFun_mul_right,
      show t + 1 - (l.length + 1) = t - l.length by omega]
    have e₂ : packFun W (fun u => x (5 * (t - l.length) + u) *
        g ((K :: l).getD (l.length + 1 - 1 - u / 5) ⟨0, 0⟩)) (5 * l.length) =
          packFun W (fun u => x (5 * (t - l.length) + u) *
            g (l.getD (l.length - 1 - u / 5) ⟨0, 0⟩)) (5 * l.length) := by
      refine packFun_congr fun u hu => ?_
      rw [show l.length + 1 - 1 - u / 5 = l.length - 1 - u / 5 + 1 by omega, List.getD_cons_succ]
    have e₃ : packFun W (fun i => x (5 * (t - l.length) + (5 * l.length + i)) *
        g ((K :: l).getD (l.length + 1 - 1 - (5 * l.length + i) / 5) ⟨0, 0⟩)) 5 =
          packFun W (fun i => x (5 * t + i) * g K) 5 := by
      refine packFun_congr fun i hi => ?_
      rw [show l.length + 1 - 1 - (5 * l.length + i) / 5 = 0 by omega, List.getD_cons_zero,
        show 5 * (t - l.length) + (5 * l.length + i) = 5 * t + i by rw [hl] at ht; omega]
    rw [e₂, e₃, show W * (5 * l.length + 5) = W * (5 * l.length) + 5 * W by ring, pow_add]
    ring

/-- A row of five columns. -/
theorem row_eq {x : ℕ → ℕ} (hx : ∀ i < 150, x i < 2 ^ W) (g : Span → ℕ) {l : List Span}
    (hl : l.length = 5) {T : ℕ} (hT : T < 6) :
    rowDigits (5 * W) (packFun W x 150) g l (5 * W * (5 * T + 4)) 0 =
      packFun W (fun u => x (25 * T + u) * g (l.getD (4 - u / 5) ⟨0, 0⟩)) 25 := by
  rw [rowDigits_eq hx g l (5 * T + 4) 0 (by omega) (by omega), hl, mul_zero, zero_add]
  refine packFun_congr fun u _ => ?_
  rw [show 5 * (5 * T + 4 + 1 - 5) = 25 * T by omega]

/-! ### The cutting of a row -/

theorem packFun_eq_zero {f : ℕ → ℕ} {n : ℕ} (h : packFun W f n = 0) : ∀ i < n, f i = 0 := by
  intro i hi
  have h₁ := (sum_eq_zero_iff.mp h) i (mem_range.mpr hi)
  exact (Nat.mul_eq_zero.mp h₁).resolve_right (Nat.two_pow_pos _).ne'

theorem small_of_land {a m n : ℕ} (h : a < 2 ^ (n + m)) (h' : a &&& (2 ^ (n + m) - 2 ^ n) = 0) :
    a < 2 ^ n := by
  have h₁ : (a &&& (2 ^ (n + m) - 2 ^ n)) >>> n = 0 := by rw [h', Nat.zero_shiftRight]
  rw [Nat.shiftRight_and_distrib] at h₁
  have e : (2 ^ (n + m) - 2 ^ n) >>> n = 2 ^ m - 1 := by
    rw [Nat.shiftRight_eq_div_pow, pow_add, ← Nat.mul_sub_one,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos n)]
  rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt] at h₁
  · rcases Nat.div_eq_zero_iff.mp h₁ with h₂ | h₂
    · exact absurd h₂ (Nat.two_pow_pos n).ne'
    · exact h₂
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n), ← pow_add, add_comm m n]
    exact h

/-- The masks of `cutOf`. -/
theorem cutOf_eq (hW : 0 < W) (k : Cut → ℕ) : cutOf P D W k = k ⟨3 * D - P,
    packFun W (fun _ => 2 ^ (W - (3 * D - P)) - 1) 25,
    packFun W (fun _ => 2 ^ (W - (3 * D - P)) - 2 ^ (P + 1)) 25, packFun W (fun _ => 1) 25⟩ := by
  rw [cutOf, force_eq, force_eq, force_eq, force_eq, ones_eq hW]
  have e (c : ℕ) : Nat.mul (packFun W (fun _ => 1) 25) c = packFun W (fun _ => c) 25 := by
    change packFun W (fun _ => 1) 25 * c = _
    rw [packFun_mul_right]
    simp only [one_mul]
  rw [e, e]
  rfl

theorem cutRow_sound (hW : 0 < W) (hP : P ≤ 3 * D) (hD : 3 * D + 1 ≤ W) {f : ℕ → ℕ}
    (hf : ∀ i < 25, f i < 2 ^ W) (e : ℕ) (k : ℕ → ℕ) {c : Cut} (hc : c = ⟨3 * D - P,
      packFun W (fun _ => 2 ^ (W - (3 * D - P)) - 1) 25,
      packFun W (fun _ => 2 ^ (W - (3 * D - P)) - 2 ^ (P + 1)) 25, packFun W (fun _ => 1) 25⟩)
    (h : cutRow c e (packFun W f 25) k ≠ 0) :
    (∀ i < 25, f i / 2 ^ (3 * D - P) < 2 ^ (P + 1)) ∧ cutRow c e (packFun W f 25) k =
      k (packFun W (fun i => f i / 2 ^ (3 * D - P) + e) 25) := by
  subst hc
  set d := 3 * D - P with hd
  have hdW : d ≤ W := by omega
  have hp (n : ℕ) : 0 < 2 ^ n := Nat.two_pow_pos n
  have hlt : ∀ i < 25, f i / 2 ^ d < 2 ^ (W - d) := fun i hi => by
    rw [Nat.div_lt_iff_lt_mul (hp d), ← pow_add, Nat.sub_add_cancel hdW]
    exact hf i hi
  have hle : 2 ^ (W - d) ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (Nat.sub_le W d)
  have e₁ : Nat.land (Nat.shiftRight (packFun W f 25) d)
      (packFun W (fun _ => 2 ^ (W - d) - 1) 25) = packFun W (fun i => f i / 2 ^ d) 25 := by
    rw [shift_land_packFun hW hdW hf fun _ _ => Nat.sub_lt (hp _) one_pos]
    refine packFun_congr fun i hi => ?_
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (hlt i hi)]
  rw [cutRow, force_eq] at h ⊢
  simp only [e₁] at h ⊢
  obtain ⟨h₁, h₂⟩ := guard_ne h
  have h₃ := Nat.eq_of_beq_eq_true h₁
  rw [land_packFun hW (fun i hi => (hlt i hi).trans_le hle)
    fun _ _ => (Nat.sub_lt (hp _) (hp _)).trans_le hle] at h₃
  refine ⟨fun i hi => ?_, ?_⟩
  · have h₄ := packFun_eq_zero h₃ i hi
    have e₂ : W - d = P + 1 + (W - d - (P + 1)) := by omega
    have h₅ := hlt i hi
    rw [e₂] at h₄ h₅
    exact small_of_land h₅ h₄
  · have e₃ : Nat.mul e (packFun W (fun _ => 1) 25) = packFun W (fun _ => e) 25 := by
      rw [Nat.mul_eq, mul_comm, packFun_mul_right]
      simp only [one_mul]
    rw [h₂, force_eq, e₃, Nat.add_eq, packFun_add]

/-! ### All rows -/

/-- The bounds of a row between two packed numbers. -/
def RowBetween (P W d : ℕ) (x y : ℕ → ℕ) (l : List Span) (T : ℕ) (R : Row) : Prop :=
  (∀ u < 25, x (25 * T + u) * (l.getD (4 - u / 5) ⟨0, 0⟩).lo / 2 ^ d < 2 ^ (P + 1) ∧
    y (25 * T + u) * (l.getD (4 - u / 5) ⟨0, 0⟩).hi / 2 ^ d < 2 ^ (P + 1)) ∧
  R.lo = packFun W (fun u => x (25 * T + u) * (l.getD (4 - u / 5) ⟨0, 0⟩).lo / 2 ^ d) 25 ∧
  R.hi = packFun W (fun u => y (25 * T + u) * (l.getD (4 - u / 5) ⟨0, 0⟩).hi / 2 ^ d + 1) 25

theorem rowsOf_sound (hB : B + 1 ≤ W) (hP : P ≤ 3 * D) (hD : 3 * D + 1 ≤ W) {c : Cut}
    (hc : c = ⟨3 * D - P, packFun W (fun _ => 2 ^ (W - (3 * D - P)) - 1) 25,
      packFun W (fun _ => 2 ^ (W - (3 * D - P)) - 2 ^ (P + 1)) 25, packFun W (fun _ => 1) 25⟩)
    {x y x' y' : ℕ → ℕ} (hx : ∀ i < 150, x i < 2 ^ B) (hy : ∀ i < 150, y i < 2 ^ B)
    (hx' : ∀ i < 150, x' i < 2 ^ B) (hy' : ∀ i < 150, y' i < 2 ^ B) :
    ∀ (Ks : List (List Span)) (k : List Row → ℕ), Ks.length ≤ 6 →
      (∀ K ∈ Ks, K.length = 5 ∧ ∀ s ∈ K, s.lo < 2 ^ (W - B) ∧ s.hi < 2 ^ (W - B)) →
      rowsOf W c (packFun W x 150) (packFun W y 150) (packFun W x' 150) (packFun W y' 150) Ks
        (25 * W * Ks.length - 5 * W) k ≠ 0 →
      ∃ rows : List Row, rows.length = Ks.length ∧ (∀ i < Ks.length, ∃ R R' : Row,
        RowBetween P W (3 * D - P) x y (Ks.getD i []) (Ks.length - 1 - i) R ∧
        RowBetween P W (3 * D - P) x' y' (Ks.getD i []) (Ks.length - 1 - i) R' ∧
        rows.getD i ⟨0, 0⟩ = ⟨R.lo + R'.lo * 2 ^ (25 * W), R.hi + R'.hi * 2 ^ (25 * W)⟩) ∧
      rowsOf W c (packFun W x 150) (packFun W y 150) (packFun W x' 150) (packFun W y' 150) Ks
        (25 * W * Ks.length - 5 * W) k = k rows
  | [], k, _, _, _ => ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩
  | K :: Ks, k, hl, hK, h => by
    have hW : 0 < W := by omega
    have hBW : 2 ^ B ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
    have hl' : (K :: Ks).length = Ks.length + 1 := rfl
    have hT : Ks.length < 6 := by rw [hl'] at hl; omega
    obtain ⟨hK₅, hKs⟩ := hK K List.mem_cons_self
    have hget (u : ℕ) : (K.getD (4 - u / 5) ⟨0, 0⟩).lo < 2 ^ (W - B) ∧
        (K.getD (4 - u / 5) ⟨0, 0⟩).hi < 2 ^ (W - B) := by
      rw [List.getD_eq_getElem _ _ (by omega : 4 - u / 5 < K.length)]
      exact hKs _ (List.getElem_mem _)
    have hprod {a b : ℕ} (ha : a < 2 ^ B) (hb : b < 2 ^ (W - B)) : a * b < 2 ^ W := by
      have := Nat.mul_lt_mul'' ha hb
      rwa [← pow_add, Nat.add_sub_cancel' (by omega : B ≤ W)] at this
    have es : 25 * W * (Ks.length + 1) - 5 * W = 5 * W * (5 * Ks.length + 4) := by
      rw [show 25 * W * (Ks.length + 1) = 5 * W * (5 * Ks.length + 4) + 5 * W by ring,
        Nat.add_sub_cancel]
    have es' : 5 * W * (5 * Ks.length + 4) - 25 * W = 25 * W * Ks.length - 5 * W := by
      rw [← es, Nat.mul_succ]
      omega
    rw [hl', es] at h ⊢
    set c₀ := rowsOf W c (packFun W x 150) (packFun W y 150) (packFun W x' 150) (packFun W y' 150)
      with hc₀
    have e (k : List Row → ℕ) : c₀ (K :: Ks) (5 * W * (5 * Ks.length + 4)) k =
      force (Nat.mul 5 W) fun G => force (Nat.mul 25 W) fun T =>
      cutRow c 0 (rowDigits G (packFun W x 150) Span.lo K (5 * W * (5 * Ks.length + 4)) 0) fun a =>
      cutRow c 1 (rowDigits G (packFun W y 150) Span.hi K (5 * W * (5 * Ks.length + 4)) 0) fun b =>
      cutRow c 0 (rowDigits G (packFun W x' 150) Span.lo K (5 * W * (5 * Ks.length + 4)) 0)
        fun a' =>
      cutRow c 1 (rowDigits G (packFun W y' 150) Span.hi K (5 * W * (5 * Ks.length + 4)) 0)
        fun b' =>
        force (Nat.add a (Nat.shiftLeft a' T)) fun l =>
          force (Nat.add b (Nat.shiftLeft b' T)) fun u =>
            c₀ Ks (Nat.sub (5 * W * (5 * Ks.length + 4)) T) fun m => k (⟨l, u⟩ :: m) := rfl
    rw [e, force_eq, force_eq] at h ⊢
    have r₁ := row_eq (fun i hi => (hx i hi).trans_le hBW) Span.lo hK₅ hT
    have r₂ := row_eq (fun i hi => (hy i hi).trans_le hBW) Span.hi hK₅ hT
    have r₃ := row_eq (fun i hi => (hx' i hi).trans_le hBW) Span.lo hK₅ hT
    have r₄ := row_eq (fun i hi => (hy' i hi).trans_le hBW) Span.hi hK₅ hT
    change cutRow c 0 (rowDigits (5 * W) _ _ _ _ _) (fun a =>
      cutRow c 1 (rowDigits (5 * W) _ _ _ _ _) fun b =>
      cutRow c 0 (rowDigits (5 * W) _ _ _ _ _) fun a' =>
        cutRow c 1 (rowDigits (5 * W) _ _ _ _ _) _) ≠ 0 at h
    change ∃ rows, _ ∧ _ ∧ cutRow c 0 (rowDigits (5 * W) _ _ _ _ _) (fun a =>
      cutRow c 1 (rowDigits (5 * W) _ _ _ _ _) fun b => cutRow c 0 (rowDigits (5 * W) _ _ _ _ _)
        fun a' => cutRow c 1 (rowDigits (5 * W) _ _ _ _ _) _) = _
    simp only [r₁, r₂, r₃, r₄] at h ⊢
    obtain ⟨h₁, q₁⟩ := cutRow_sound hW hP hD (fun u hu => hprod (hx _ (by omega)) (hget u).1) 0 _
      hc h
    rw [q₁] at h ⊢
    obtain ⟨h₂, q₂⟩ := cutRow_sound hW hP hD (fun u hu => hprod (hy _ (by omega)) (hget u).2) 1 _
      hc h
    rw [q₂] at h ⊢
    obtain ⟨h₃, q₃⟩ := cutRow_sound hW hP hD (fun u hu => hprod (hx' _ (by omega)) (hget u).1) 0 _
      hc h
    rw [q₃] at h ⊢
    obtain ⟨h₄, q₄⟩ := cutRow_sound hW hP hD (fun u hu => hprod (hy' _ (by omega)) (hget u).2) 1 _
      hc h
    rw [q₄, force_eq, force_eq, left_eq, left_eq] at h ⊢
    change c₀ Ks (5 * W * (5 * Ks.length + 4) - 25 * W) _ ≠ 0 at h
    change ∃ rows, _ ∧ _ ∧ c₀ Ks (5 * W * (5 * Ks.length + 4) - 25 * W) _ = _
    rw [es'] at h ⊢
    obtain ⟨rows, h₅, h₆, h₇⟩ := rowsOf_sound hB hP hD hc hx hy hx' hy' Ks _ hT.le
      (fun K hK' => hK K (List.mem_cons_of_mem _ hK')) h
    refine ⟨_ :: rows, by rw [List.length_cons, h₅], fun i hi => ?_, h₇⟩
    rcases i with _ | i
    · refine ⟨⟨_, _⟩, ⟨_, _⟩, ⟨fun u hu => ⟨h₁ u hu, h₂ u hu⟩, rfl, rfl⟩,
        ⟨fun u hu => ⟨h₃ u hu, h₄ u hu⟩, rfl, rfl⟩, ?_⟩
      simp only [List.getD_cons_zero, add_zero]
      rfl
    · obtain ⟨R, R', h₈, h₉, h₁₀⟩ := h₆ i (by omega)
      rw [show Ks.length + 1 - 1 - (i + 1) = Ks.length - 1 - i by omega, List.getD_cons_succ,
        List.getD_cons_succ]
      exact ⟨R, R', h₈, h₉, h₁₀⟩

/-! ### The table -/

/-- The value of the polynomial with the number `k`. -/
noncomputable def laneValue (r η : ℝ) (k : ℕ) : ℝ := evalTerms (lanePoly k) r η

/-- One row encloses the positive parts of the products of the factors and the polynomials. -/
theorem RowBetween.holds (hP : P ≤ 3 * D) {x y : ℕ → ℕ} {l : List Span} {T : ℕ} {R : Row}
    (h : RowBetween P W (3 * D - P) x y l T R) {v : ℕ → ℝ} {κ : ℕ → ℝ}
    (hl : ∀ j < 5, (l.getD j ⟨0, 0⟩).Holds D (κ j)) (hv : ∀ u < 25, 0 ≤ v u ∧
      (x (25 * T + (24 - u)) : ℝ) ≤ 2 ^ (D + D) * v u ∧
        2 ^ (D + D) * v u ≤ y (25 * T + (24 - u))) :
    R.Holds P W fun m => κ (m / 5) * v m := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun m => x (25 * T + (24 - m)) * (l.getD (4 - (24 - m) / 5) ⟨0, 0⟩).lo / 2 ^ (3 * D - P),
    fun m => y (25 * T + (24 - m)) * (l.getD (4 - (24 - m) / 5) ⟨0, 0⟩).hi / 2 ^ (3 * D - P) + 1,
    ?_, ?_, fun m hm => ?_⟩
  · rw [Packed, h₂]
    exact packFun_congr fun u hu => by simp only [show 24 - (24 - u) = u by omega]
  · rw [Packed, h₃]
    exact packFun_congr fun u hu => by simp only [show 24 - (24 - u) = u by omega]
  · obtain ⟨h₄, h₅⟩ := h₁ (24 - m) (by omega)
    obtain ⟨h₆, h₇, h₈⟩ := hv m hm
    have hj : 4 - (24 - m) / 5 = m / 5 := by omega
    rw [hj] at h₄ h₅
    simp only [hj]
    have hK := hl (m / 5) (by omega)
    obtain ⟨h₉, h₁₀⟩ := holds_ends hK
    have hκ := hK.nonneg
    refine ⟨h₄.le, h₅, ?_⟩
    have hd := two_pos (3 * D - P)
    have hP' := two_pos P
    have e₁ : (2 : ℝ) ^ (D + D) * v m * (2 ^ D * κ (m / 5)) / 2 ^ (3 * D - P) =
        2 ^ P * (κ (m / 5) * v m) := by
      rw [div_eq_iff hd.ne']
      have : (2 : ℝ) ^ P * 2 ^ (3 * D - P) = 2 ^ (D + D) * 2 ^ D := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      linear_combination (-(κ (m / 5) * v m)) * this
    constructor
    · refine scaled_le (le_trans ?_ e₁.le)
      have h₁₁ := (div_bounds (x (25 * T + (24 - m)) * (l.getD (m / 5) ⟨0, 0⟩).lo)
        (Nat.two_pow_pos (3 * D - P))).1
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at h₁₁
      refine le_trans h₁₁ ((div_le_div_iff_of_pos_right hd).mpr ?_)
      exact mul_le_mul h₇ h₉ (Nat.cast_nonneg _) (by positivity)
    · refine le_scaled (le_trans e₁.ge ?_)
      have h₁₁ := (div_bounds (y (25 * T + (24 - m)) * (l.getD (m / 5) ⟨0, 0⟩).hi)
        (Nat.two_pow_pos (3 * D - P))).2
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at h₁₁
      rw [Nat.cast_add, Nat.cast_one]
      refine le_trans ((div_le_div_iff_of_pos_right hd).mpr ?_) h₁₁.le
      exact mul_le_mul h₈ h₁₀ (by positivity) (Nat.cast_nonneg _)

/-- **The rows of the table.** The digit `m` of the row `i` belongs to the polynomial `25 i + m`. -/
theorem tableRows_yields {r η : ℝ} {L : List Layer} {h : Span} {Ks : List (List Span)}
    (hL : LayersHold D W r L) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hh : h.Holds D η) (hη : η ≤ 3)
    (hKs : Ks.length = 6) (hK : ∀ K ∈ Ks, K.length = 5 ∧ ∀ s ∈ K, s.hi < 2 ^ (W - B))
    {κ : ℕ → ℕ → ℝ} (hκ : ∀ i < 6, ∀ j < 5, ((Ks.getD i []).getD j ⟨0, 0⟩).Holds D (κ i j)) :
    Yields (fun rows : List Row => rows.length = 6 ∧ ∀ i < 6, ∃ R R' : Row,
      R.Holds P W (fun m => κ i (m / 5) * max (laneValue r η (25 * i + m)) 0) ∧
      R'.Holds P W (fun m => κ i (m / 5) * max (-laneValue r η (25 * i + m)) 0) ∧
      rows.getD i ⟨0, 0⟩ = ⟨R.lo + R'.lo * 2 ^ (25 * W), R.hi + R'.hi * 2 ^ (25 * W)⟩)
      (tableRows P D B W L h Ks) := fun k hk => by
  rw [tableRows] at hk ⊢
  obtain ⟨h₁, h₂⟩ := guard_ne hk
  rw [h₂] at hk ⊢
  rw [sizesOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h₁
  have hB : 2 * D + 41 ≤ B := Nat.le_of_ble_eq_true h₁.1
  have hW₁ : B + 1 ≤ W := Nat.le_of_ble_eq_true h₁.2.1
  have hP : P ≤ 3 * D := Nat.le_of_ble_eq_true h₁.2.2.1
  have hD : 3 * D + 1 ≤ W := Nat.le_of_ble_eq_true h₁.2.2.2
  have hW : 0 < W := by omega
  obtain ⟨_, _, e, h₃, ⟨p, ep, hp⟩, ⟨n, en, hn⟩⟩ := layerSum_sound hL hr₀ hr₁ hh _
  rw [h₃, ep, en] at hk ⊢
  obtain ⟨h₄, h₅⟩ := guard_ne hk
  rw [h₅] at hk ⊢
  have he : e < 2 ^ (B - 1) := Nat.le_of_ble_eq_true h₄
  have hB₁ : 2 ^ B = 2 * 2 ^ (B - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hB₂ : 2 ^ (D + D) * 2 ^ 40 ≤ 2 ^ (B - 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have hsize {f : ℕ → ℕ} {V : ℕ → ℝ} (hV : ∀ q < 150, V q ≤ 2 ^ 40)
      (hf : ∀ q < 150, (f q : ℝ) ≤ 2 ^ (D + D) * V q) : ∀ q < 150, f q ≤ 2 ^ (B - 1) := by
    intro q hq
    have h₆ : (f q : ℝ) ≤ ((2 ^ (D + D) * 2 ^ 40 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      exact (hf q hq).trans (mul_le_mul_of_nonneg_left (hV q hq) (by positivity))
    exact (Nat.cast_le.mp h₆).trans hB₂
  have hp₁ := hsize (fun q _ => (part_le (by omega : 149 - q < 150) hr₀ hr₁ hh.nonneg hη).1)
    fun q hq => (hp q hq).1
  have hn₁ := hsize (fun q _ => (part_le (by omega : 149 - q < 150) hr₀ hr₁ hh.nonneg hη).2)
    fun q hq => (hn q hq).1
  have hpos : 0 < 2 ^ (B - 1) := Nat.two_pow_pos _
  have hBs : 2 ^ (B + 1) = 2 * 2 ^ B := pow_succ' 2 B
  simp only [force_eq, ones_eq hW] at hk ⊢
  have a₁ : Nat.shiftLeft (packFun W (fun _ => 1) 150) B = packFun W (fun _ => 2 ^ B) 150 := by
    rw [left_eq, packFun_mul_right]; simp only [one_mul]
  have a₂ : Nat.mul (packFun W (fun _ => 1) 150) e = packFun W (fun _ => e) 150 := by
    change packFun W (fun _ => 1) 150 * e = _
    rw [packFun_mul_right]; simp only [one_mul]
  have a₃ : Nat.sub (Nat.add (packFun W p 150) (packFun W (fun _ => 2 ^ B) 150))
      (Nat.add (packFun W n 150) (packFun W (fun _ => e) 150)) =
        packFun W (fun q => p q + 2 ^ B - (n q + e)) 150 := by
    change packFun W p 150 + _ - (packFun W n 150 + _) = _
    rw [packFun_add, packFun_add]
    exact packFun_sub fun q hq => by have := hn₁ q hq; omega
  have a₄ : Nat.sub (Nat.add (Nat.add (packFun W p 150) (packFun W (fun _ => 2 ^ B) 150))
      (packFun W (fun _ => e) 150)) (packFun W n 150) =
        packFun W (fun q => p q + 2 ^ B + e - n q) 150 := by
    change packFun W p 150 + _ + _ - packFun W n 150 = _
    rw [packFun_add, packFun_add]
    exact packFun_sub fun q hq => by have := hn₁ q hq; omega
  have a₅ : Nat.shiftLeft (packFun W (fun _ => 2 ^ B) 150) 1 =
      packFun W (fun _ => 2 ^ B * 2 ^ 1) 150 := by rw [left_eq, packFun_mul_right]
  have a₆ {f : ℕ → ℕ} (hf : ∀ q < 150, f q ≤ 2 ^ B * 2 ^ 1) :
      Nat.sub (packFun W (fun _ => 2 ^ B * 2 ^ 1) 150) (packFun W f 150) =
        packFun W (fun q => 2 ^ B * 2 ^ 1 - f q) 150 := packFun_sub hf
  rw [a₁, a₂, a₃, a₄, a₅, a₆ fun q hq => by have := hp₁ q hq; omega,
    a₆ fun q hq => by have := hp₁ q hq; omega,
    above_packFun hW₁ fun q hq => by have := hp₁ q hq; have := hn₁ q hq; omega,
    above_packFun hW₁ fun q hq => by have := hp₁ q hq; have := hn₁ q hq; omega,
    above_packFun hW₁ fun q hq => by have := hp₁ q hq; have := hn₁ q hq; omega,
    above_packFun hW₁ fun q hq => by have := hp₁ q hq; have := hn₁ q hq; omega,
    cutOf_eq hW] at hk ⊢
  have es : Nat.mul 145 W = 25 * W * Ks.length - 5 * W := by
    rw [hKs]
    change 145 * W = _
    omega
  rw [es] at hk ⊢
  have hlo : ∀ K ∈ Ks, ∀ s ∈ K, s.lo < 2 ^ (W - B) := by
    intro K hK' s hs
    refine lt_of_le_of_lt ?_ ((hK K hK').2 s hs)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hK'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have := hκ i (hKs ▸ hi) j ((hK _ hK').1 ▸ hj)
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at this
    exact holds_le this
  obtain ⟨rows, h₆, h₇, h₈⟩ := rowsOf_sound hW₁ hP hD rfl
    (fun q hq => by have := hp₁ q hq; have := hn₁ q hq; omega)
    (fun q hq => by have := hp₁ q hq; have := hn₁ q hq; omega)
    (fun q hq => by have := hp₁ q hq; have := hn₁ q hq; omega)
    (fun q hq => by have := hp₁ q hq; have := hn₁ q hq; omega) Ks k hKs.le
    (fun K hK' => ⟨(hK K hK').1, fun s hs => ⟨hlo K hK' s hs, (hK K hK').2 s hs⟩⟩) hk
  · refine ⟨rows, ⟨h₆.trans hKs, fun i hi => ?_⟩, h₈⟩
    obtain ⟨R, R', h₉, h₁₀, h₁₁⟩ := h₇ i (hKs.symm ▸ hi)
    rw [hKs] at h₉ h₁₀
    have key (u : ℕ) (hu : u < 25) : 25 * (6 - 1 - i) + (24 - u) < 150 ∧
        149 - (25 * (6 - 1 - i) + (24 - u)) = 25 * i + u := by omega
    have hD₂ : (0 : ℝ) < 2 ^ (D + D) := by positivity
    have hval (u : ℕ) (hu : u < 25) : laneValue r η (25 * i + u) =
        positivePart (25 * i + u) r η - negativePart (25 * i + u) r η :=
      lanePoly_eq (by omega) r η
    refine ⟨R, R', h₉.holds hP (hκ i hi) fun u hu => ?_, h₁₀.holds hP (hκ i hi) fun u hu => ?_,
      h₁₁⟩
    · obtain ⟨hq, eq⟩ := key u hu
      have b₁ := hp _ hq
      have b₂ := hn _ hq
      have b₃ := hn₁ _ hq
      beta_reduce at b₁ b₂
      rw [eq] at b₁ b₂
      generalize 25 * (6 - 1 - i) + (24 - u) = q at *
      rw [hval u hu]
      have b₄ : (2 : ℝ) ^ (D + D) * (positivePart (25 * i + u) r η -
        negativePart (25 * i + u) r η) ≤ ((p q + 2 ^ B + e - n q - 2 ^ B : ℕ) : ℝ) := by
        have : p q + e ≤ p q + 2 ^ B + e - n q - 2 ^ B + n q := by omega
        have : ((p q + e : ℕ) : ℝ) ≤ ((p q + 2 ^ B + e - n q - 2 ^ B + n q : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at this ⊢
        rw [mul_sub]
        linarith [b₁.2, b₂.1]
      refine ⟨le_max_right _ _, ?_, ?_⟩
      · rcases Nat.lt_or_ge (n q + e) (p q) with b₅ | b₅
        · have : p q + 2 ^ B - (n q + e) - 2 ^ B + (n q + e) = p q := by omega
          have b₆ : ((p q + 2 ^ B - (n q + e) - 2 ^ B : ℕ) : ℝ) + (n q + e) = p q := by
            exact_mod_cast this
          have := mul_le_mul_of_nonneg_left (le_max_left (positivePart (25 * i + u) r η -
            negativePart (25 * i + u) r η) 0) hD₂.le
          rw [mul_sub] at this
          linarith [b₁.1, b₂.2]
        · rw [show p q + 2 ^ B - (n q + e) - 2 ^ B = 0 by omega]
          rw [Nat.cast_zero]
          exact mul_nonneg hD₂.le (le_max_right _ (0 : ℝ))
      · rcases max_cases (positivePart (25 * i + u) r η - negativePart (25 * i + u) r η) 0
          with b₅ | b₅
        · rw [b₅.1]; exact b₄
        · rw [b₅.1, mul_zero]; exact Nat.cast_nonneg _
    · obtain ⟨hq, eq⟩ := key u hu
      have b₁ := hp _ hq
      have b₂ := hn _ hq
      have b₃ := hn₁ _ hq
      have b₀ := hp₁ _ hq
      beta_reduce at b₁ b₂
      rw [eq] at b₁ b₂
      generalize 25 * (6 - 1 - i) + (24 - u) = q at *
      rw [hval u hu]
      have b₄ : (2 : ℝ) ^ (D + D) * -(positivePart (25 * i + u) r η -
        negativePart (25 * i + u) r η) ≤
          ((2 ^ B * 2 ^ 1 - (p q + 2 ^ B - (n q + e)) - 2 ^ B : ℕ) : ℝ) := by
        have : n q + e ≤ 2 ^ B * 2 ^ 1 - (p q + 2 ^ B - (n q + e)) - 2 ^ B + p q := by omega
        have : ((n q + e : ℕ) : ℝ) ≤
            ((2 ^ B * 2 ^ 1 - (p q + 2 ^ B - (n q + e)) - 2 ^ B + p q : ℕ) : ℝ) := by
          exact_mod_cast this
        rw [Nat.cast_add, Nat.cast_add] at this
        rw [mul_neg, mul_sub]
        linarith [b₁.1, b₂.2]
      refine ⟨le_max_right _ _, ?_, ?_⟩
      · rcases Nat.lt_or_ge (p q + e) (n q) with b₅ | b₅
        · have : 2 ^ B * 2 ^ 1 - (p q + 2 ^ B + e - n q) - 2 ^ B + (p q + e) = n q := by omega
          have b₆ : ((2 ^ B * 2 ^ 1 - (p q + 2 ^ B + e - n q) - 2 ^ B : ℕ) : ℝ) + (p q + e) =
              n q := by exact_mod_cast this
          have := mul_le_mul_of_nonneg_left (le_max_left (-(positivePart (25 * i + u) r η -
            negativePart (25 * i + u) r η)) 0) hD₂.le
          rw [mul_neg, mul_sub] at this
          linarith [b₁.2, b₂.1]
        · rw [show 2 ^ B * 2 ^ 1 - (p q + 2 ^ B + e - n q) - 2 ^ B = 0 by omega]
          rw [Nat.cast_zero]
          exact mul_nonneg hD₂.le (le_max_right _ (0 : ℝ))
      · rcases max_cases (-(positivePart (25 * i + u) r η - negativePart (25 * i + u) r η)) 0
          with b₅ | b₅
        · rw [b₅.1]; exact b₄
        · rw [b₅.1, mul_zero]; exact Nat.cast_nonneg _

end QED.FourLoop.SetFourA.Num.NodeTable
end
