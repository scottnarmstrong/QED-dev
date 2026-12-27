/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.NodeDigits
public import QED.FourLoop.SetFourA.Num.NodeTableReal
import Mathlib.Data.List.GetD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The values of the polynomials of the table

The digit `149 - k` of the packed numbers `p`, `n` which `layerSum` computes belongs to the
polynomial `k` of the table: `p` and `n` are lower bounds for its positive and its negative part,
and `e` is a common bound for the errors (`layerSum_sound`). The part which depends only on `r` is
`layers`; its meaning is the property `LayersHold`, which can be used for many shapes.
-/

@[expose] public section
namespace QED.FourLoop.SetFourA.Num.NodeTable
open Eval Finset NodeSpan

/-! ### The powers of `r` -/

/-- The powers of `r`, rounded down. -/
def powerDown (D r : ℕ) : ℕ → ℕ
  | 0 => 2 ^ D
  | a + 1 => mulDown D (powerDown D r a) r

theorem powerDown_bounds {D r₀ : ℕ} {r : ℝ} (h₀ : (r₀ : ℝ) ≤ 2 ^ D * r) (h₁ : 2 ^ D * r ≤ r₀ + 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : ∀ a, (powerDown D r₀ a : ℝ) ≤ 2 ^ D * r ^ a ∧
      2 ^ D * r ^ a ≤ powerDown D r₀ a + 2 * a
  | 0 => by simp [powerDown]
  | a + 1 => by
    obtain ⟨h₂, h₃⟩ := powerDown_bounds h₀ h₁ hr₀ hr₁ a
    obtain ⟨h₄, h₅⟩ := shift_bounds (powerDown D r₀ a * r₀) D
    have hD := two_pos D
    have hp : 2 ^ D * r ^ a ≤ (2 : ℝ) ^ D := by
      have := pow_le_one₀ (n := a) hr₀ hr₁
      nlinarith
    have hp₀ : (0 : ℝ) ≤ powerDown D r₀ a := Nat.cast_nonneg _
    have e : (2 : ℝ) ^ D * r ^ (a + 1) = 2 ^ D * r ^ a * (2 ^ D * r) / 2 ^ D := by
      field_simp
      ring
    rw [Nat.cast_mul] at h₄ h₅
    change ((Nat.shiftRight (powerDown D r₀ a * r₀) D : ℕ) : ℝ) ≤ _ ∧
      _ ≤ ((Nat.shiftRight (powerDown D r₀ a * r₀) D : ℕ) : ℝ) + _
    rw [e]
    constructor
    · refine h₄.trans ((div_le_div_iff_of_pos_right hD).mpr ?_)
      exact mul_le_mul h₂ h₀ (Nat.cast_nonneg _) (by positivity)
    · have h₆ : 2 ^ D * r ^ a * (2 ^ D * r) ≤
          powerDown D r₀ a * r₀ + (1 + 2 * a) * 2 ^ D := by
        have h₇ : 2 ^ D * r ^ a * (2 ^ D * r) ≤ 2 ^ D * r ^ a * r₀ + 2 ^ D := by nlinarith
        have h₈ : 2 ^ D * r ^ a * r₀ ≤ (powerDown D r₀ a + 2 * a) * (r₀ : ℝ) := by gcongr
        have h₉ : (r₀ : ℝ) ≤ 2 ^ D := h₀.trans (by nlinarith)
        have h₁₀ : 2 * (a : ℝ) * r₀ ≤ 2 * a * 2 ^ D := by gcongr
        nlinarith
      have h₇ := (div_le_div_iff_of_pos_right hD).mpr h₆
      rw [add_div, mul_div_cancel_right₀ _ hD.ne'] at h₇
      push_cast
      linarith

theorem powerDown_lt {D r₀ : ℕ} (h : r₀ ≤ 2 ^ D) : ∀ a, powerDown D r₀ a < 2 ^ (D + 1)
  | 0 => Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self D)
  | a + 1 => by
    have h₁ := powerDown_lt h a
    change (powerDown D r₀ a * r₀) >>> D < _
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_le_of_le_mul ((Nat.mul_le_mul_left _ h).trans_eq (mul_comm _ _))).trans_lt h₁

theorem powerDigits_eq (D r₀ : ℕ) : ∀ n a, powerDigits D r₀ n (powerDown D r₀ a) =
    packFun (D + 1) (fun i => powerDown D r₀ (a + i)) n
  | 0, a => by simp [powerDigits, packFun]
  | n + 1, a => by
    have e : powerDigits D r₀ (n + 1) (powerDown D r₀ a) = powerDown D r₀ a +
        (force (powerDown D r₀ (a + 1)) (powerDigits D r₀ n)) <<< (D + 1) := rfl
    rw [e, force_eq, powerDigits_eq D r₀ n (a + 1), Nat.shiftLeft_eq, packFun_mul_right, packFun,
      packFun, sum_range_succ', add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.mul_succ, pow_add, add_assoc, add_comm 1 i]
      ring
    · simp

theorem lane_packFun {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    lane w (packFun w f n) i = f i := by
  have h := group_packFun hf (a := i) (c := 1) hi
  have e : packFun w (fun j => f (i + j)) 1 = f i := by simp [packFun]
  rw [e] at h
  change (packFun w f n >>> (w * i)) % 2 ^ (w * 1) = _ at h
  rw [Nat.shiftRight_eq_div_pow, mul_one] at h
  rw [lane_eq, h]

/-! ### The terms -/

theorem termSum_bounds {D r₀ : ℕ} {r : ℝ} (h₀ : (r₀ : ℝ) ≤ 2 ^ D * r) (h₁ : 2 ^ D * r ≤ r₀ + 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : ∀ l : List (ℕ × ℕ), (∀ t ∈ l, t.1 < 17) →
      (termSum D (powerDigits D r₀ 17 (2 ^ D)) l : ℝ) ≤ 2 ^ D * value l r ∧
        2 ^ D * value l r ≤ termSum D (powerDigits D r₀ 17 (2 ^ D)) l + 32 * size l
  | [], _ => by simp [termSum, value, size]
  | t :: l, hl => by
    have ih := termSum_bounds h₀ h₁ hr₀ hr₁ l fun s hs => hl s (List.mem_cons_of_mem t hs)
    have ht := hl t List.mem_cons_self
    have hD := two_pos D
    have hr : r₀ ≤ 2 ^ D := by
      have : (r₀ : ℝ) ≤ 2 ^ D := h₀.trans (by nlinarith)
      exact_mod_cast this
    set R := powerDigits D r₀ 17 (2 ^ D) with hR
    have e : lane (D + 1) R t.1 = powerDown D r₀ t.1 := by
      have e₁ := powerDigits_eq D r₀ 17 0
      rw [hR]
      change lane (D + 1) (powerDigits D r₀ 17 (powerDown D r₀ 0)) t.1 = _
      rw [e₁, lane_packFun (fun i _ => powerDown_lt hr _) ht, zero_add]
    have e₂ : termSum D R (t :: l) = t.2 * lane (D + 1) R t.1 + termSum D R l := rfl
    have e₃ : value (t :: l) r = t.2 * r ^ t.1 + value l r := by simp [value]
    have e₄ : size (t :: l) = t.2 + size l := by simp [size]
    obtain ⟨h₂, h₃⟩ := powerDown_bounds h₀ h₁ hr₀ hr₁ t.1
    have h₄ : ((t.1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast Nat.le_of_lt_succ ht
    have h₅ : (0 : ℝ) ≤ t.2 := Nat.cast_nonneg _
    rw [e₂, e₃, e₄, e]
    push_cast
    constructor
    · have := mul_le_mul_of_nonneg_left h₂ h₅
      nlinarith [ih.1]
    · have h₆ : 2 ^ D * r ^ t.1 ≤ powerDown D r₀ t.1 + 32 := by linarith
      have := mul_le_mul_of_nonneg_left h₆ h₅
      nlinarith [ih.2]

theorem value_nonneg {r : ℝ} (hr : 0 ≤ r) : ∀ l, 0 ≤ value l r
  | [] => by simp [value]
  | t :: l => by
    have := value_nonneg hr l
    rw [value, List.map_cons, List.sum_cons]
    exact add_nonneg (by positivity) this

theorem value_le_size {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : ∀ l, value l r ≤ size l
  | [] => by simp [value, size]
  | t :: l => by
    have ih := value_le_size hr₀ hr₁ l
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := t.1) hr₀ hr₁) (Nat.cast_nonneg t.2)
    simp only [value, size, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
    linarith

theorem layerPart_eq (D W R : ℕ) (f : Split → List (ℕ × ℕ)) : ∀ c : List Split,
    layerPart D W R f c = packFun W (fun q => termSum D R (f (c.getD q ([], [])))) c.length
  | [] => rfl
  | s :: c => by
    have e : layerPart D W R f (s :: c) =
        termSum D R (f s) + layerPart D W R f c <<< W := rfl
    rw [e, layerPart_eq D W R f c, Nat.shiftLeft_eq, packFun_mul_right, List.length_cons, packFun,
      packFun, sum_range_succ', add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.mul_succ, pow_add, List.getD_cons_succ]
      ring
    · simp

/-- What the coefficients for one `r` are. -/
def LayersHold (D W : ℕ) (r : ℝ) (L : List Layer) : Prop :=
  L.length = 12 ∧ ∀ b < 12, ∃ p n : ℕ → ℕ, (L.getD b ⟨0, 0⟩).pos = packFun W p 150 ∧
    (L.getD b ⟨0, 0⟩).neg = packFun W n 150 ∧ ∀ q < 150,
      ((p q : ℝ) ≤ 2 ^ D * value (split b (149 - q)).1 r ∧
        2 ^ D * value (split b (149 - q)).1 r ≤ p q + 2 ^ 26) ∧
      ((n q : ℝ) ≤ 2 ^ D * value (split b (149 - q)).2 r ∧
        2 ^ D * value (split b (149 - q)).2 r ≤ n q + 2 ^ 26)

theorem layers_eq (D W R : ℕ) : ∀ (c : List (List Split)) (k : List Layer → ℕ),
    layers D W R c k = k (c.map fun c => ⟨layerPart D W R (fun s => s.1) c,
      layerPart D W R (fun s => s.2) c⟩)
  | [], k => rfl
  | c :: cs, k => by
    have e : layers D W R (c :: cs) k = force (layerPart D W R (fun s => s.1) c) fun p =>
      force (layerPart D W R (fun s => s.2) c) fun n => layers D W R cs fun l =>
        k (⟨p, n⟩ :: l) := rfl
    rw [e, force_eq, force_eq, layers_eq D W R cs]
    rfl

theorem coefficients_length : coefficients.length = 12 ∧
    ∀ b < 12, (coefficients.getD b []).length = 150 := by
  have h := coefficients_test
  simp only [Bool.and_eq_true] at h
  have h₁ := Nat.eq_of_beq_eq_true h.2.1
  refine ⟨h₁, fun b hb => ?_⟩
  have h₂ := List.all_eq_true.mp h.2.2.1 (coefficients.getD b []) (by
    rw [List.getD_eq_getElem _ _ (h₁.symm ▸ hb)]
    exact List.getElem_mem _)
  exact Nat.eq_of_beq_eq_true h₂

/-- **The coefficients for one `r`.** -/
theorem layers_hold {D W r₀ : ℕ} {r : ℝ} (h₀ : (r₀ : ℝ) ≤ 2 ^ D * r) (h₁ : 2 ^ D * r ≤ r₀ + 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (k : List Layer → ℕ) : ∃ L, LayersHold D W r L ∧
      layers D W (powerDigits D r₀ 17 (2 ^ D)) coefficients k = k L := by
  refine ⟨_, ⟨?_, fun b hb => ?_⟩, layers_eq _ _ _ _ _⟩
  · rw [List.length_map]; exact coefficients_length.1
  · have hl := coefficients_length.2 b hb
    have e : (coefficients.map fun c => (⟨layerPart D W (powerDigits D r₀ 17 (2 ^ D))
        (fun s => s.1) c, layerPart D W (powerDigits D r₀ 17 (2 ^ D)) (fun s => s.2) c⟩ :
          Layer)).getD b ⟨0, 0⟩ = ⟨layerPart D W (powerDigits D r₀ 17 (2 ^ D)) (fun s => s.1)
            (coefficients.getD b []), layerPart D W (powerDigits D r₀ 17 (2 ^ D)) (fun s => s.2)
              (coefficients.getD b [])⟩ := by
      have hb' : b < coefficients.length := coefficients_length.1.symm ▸ hb
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map,
        List.getD_eq_getElem _ _ hb']
    rw [e]
    refine ⟨_, _, (layerPart_eq _ _ _ _ _).trans (by rw [hl]),
      (layerPart_eq _ _ _ _ _).trans (by rw [hl]), fun q hq => ?_⟩
    have hq' : 149 - (149 - q) = q := by omega
    have e₁ : (coefficients.getD b []).getD q ([], []) = split b (149 - q) := by rw [split, hq']
    obtain ⟨-, h₂, h₃, h₄⟩ := entry_ok (k := 149 - q) (by omega) hb
    simp only [e₁]
    have h₅ := termSum_bounds h₀ h₁ hr₀ hr₁ _ h₂
    have h₆ := termSum_bounds h₀ h₁ hr₀ hr₁ _ h₃
    have h₇ : (32 : ℝ) * size (split b (149 - q)).1 ≤ 2 ^ 26 := by
      have : 32 * size (split b (149 - q)).1 ≤ 2 ^ 26 := by omega
      exact_mod_cast this
    have h₈ : (32 : ℝ) * size (split b (149 - q)).2 ≤ 2 ^ 26 := by
      have : 32 * size (split b (149 - q)).2 ≤ 2 ^ 26 := by omega
      exact_mod_cast this
    exact ⟨⟨h₅.1, h₅.2.trans (by linarith)⟩, h₆.1, h₆.2.trans (by linarith)⟩

/-! ### The sum over the powers of `h` -/

theorem holds_ends {P : ℕ} {s : Span} {x : ℝ} (h : s.Holds P x) :
    (s.lo : ℝ) ≤ 2 ^ P * x ∧ 2 ^ P * x ≤ s.hi := by
  have hP := two_pos P
  have h₁ : (s.lo : ℝ) / 2 ^ P ≤ x := h.lower
  have h₂ : x ≤ (s.hi : ℝ) / 2 ^ P := h.upper
  rw [div_le_iff₀ hP, mul_comm] at h₁
  rw [le_div_iff₀ hP, mul_comm] at h₂
  exact ⟨h₁, h₂⟩

theorem holds_le {P : ℕ} {s : Span} {x : ℝ} (h : s.Holds P x) : s.lo ≤ s.hi := by
  obtain ⟨h₁, h₂⟩ := holds_ends h
  exact_mod_cast h₁.trans h₂

/-- The packed number `X` has digits which are lower bounds for `2 ^ N * v`, with the error `e`. -/
def LowerDigits (W N : ℕ) (e : ℝ) (X : ℕ) (v : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℕ, X = packFun W p 150 ∧ ∀ q < 150, (p q : ℝ) ≤ 2 ^ N * v q ∧ 2 ^ N * v q ≤ p q + e

theorem LowerDigits.step {D W X A e : ℕ} {H : Span} {v V : ℕ → ℝ} {η : ℝ}
    (hX : LowerDigits W (D + D) e X v) (hA : LowerDigits W D (2 ^ 26) A V) (hH : H.Holds D η)
    (hV : ∀ q < 150, V q ≤ 2 ^ 21) :
    LowerDigits W (D + D) ((e + ((H.hi - H.lo) * 2 ^ (D + 21) + H.hi * 2 ^ 26) : ℕ) : ℝ)
      (X + H.lo * A) fun q => v q + η * V q := by
  obtain ⟨p, eX, hp⟩ := hX
  obtain ⟨a, eA, ha⟩ := hA
  obtain ⟨h₁, h₂⟩ := holds_ends hH
  have h₀ := holds_le hH
  have hη := hH.nonneg
  have hD := two_pos D
  refine ⟨fun q => p q + a q * H.lo, ?_, fun q hq => ?_⟩
  · rw [eX, eA, mul_comm, packFun_mul_right, packFun_add]
  · obtain ⟨h₃, h₄⟩ := hp q hq
    obtain ⟨h₅, h₆⟩ := ha q hq
    have h₇ := hV q hq
    have h₈ : (0 : ℝ) ≤ a q := Nat.cast_nonneg _
    have h₉ : (0 : ℝ) ≤ H.lo := Nat.cast_nonneg _
    have h₁₀ : (a q : ℝ) ≤ 2 ^ (D + 21) := by
      rw [pow_add]
      exact h₅.trans (mul_le_mul_of_nonneg_left h₇ hD.le)
    have e₁ : (2 : ℝ) ^ (D + D) * (v q + η * V q) =
        2 ^ (D + D) * v q + 2 ^ D * η * (2 ^ D * V q) := by rw [pow_add]; ring
    rw [e₁]
    push_cast [Nat.cast_sub h₀]
    constructor
    · have := mul_le_mul h₅ h₁ h₉ (h₈.trans h₅)
      linarith
    · have h₁₁ : 2 ^ D * η * (2 ^ D * V q) ≤ H.hi * (a q + 2 ^ 26) :=
        mul_le_mul h₂ h₆ (h₈.trans h₅) (Nat.cast_nonneg _)
      have h₁₂ : ((H.hi : ℝ) - H.lo) * a q ≤ (H.hi - H.lo) * 2 ^ (D + 21) :=
        mul_le_mul_of_nonneg_left h₁₀ (sub_nonneg.mpr (by exact_mod_cast h₀))
      have h₁₃ : (H.hi : ℝ) * (a q + 2 ^ 26) =
          a q * H.lo + ((H.hi - H.lo) * a q + H.hi * 2 ^ 26) := by ring
      rw [h₁₃, show (2 : ℝ) ^ 26 = 67108864 by norm_num] at h₁₁
      generalize (2 : ℝ) ^ (D + 21) = c' at *
      linarith

theorem layerSum_cons (D : ℕ) (h : Span) (k : ℕ → ℕ → ℕ → ℕ) (L : Layer) (l : List Layer)
    (H : Span) (p n e : ℕ) : layerSum D h k (L :: l) H p n e =
      layerSum D h k l (H.mul D h) (p + H.lo * L.pos) (n + H.lo * L.neg)
        (e + ((H.hi - H.lo) * 2 ^ (D + 21) + H.hi * 2 ^ 26)) := by
  have e₁ : layerSum D h k (L :: l) H p n e =
    force (Nat.add p (Nat.mul H.lo L.pos)) fun p => force (Nat.add n (Nat.mul H.lo L.neg)) fun n =>
      force (Nat.add e (Nat.add (Nat.shiftLeft (Nat.sub H.hi H.lo) (Nat.add D 21))
        (Nat.shiftLeft H.hi 26))) fun e => bind (H.mul D h) fun H => layerSum D h k l H p n e := rfl
  have e₂ : Nat.add e (Nat.add (Nat.shiftLeft (Nat.sub H.hi H.lo) (Nat.add D 21))
      (Nat.shiftLeft H.hi 26)) = e + ((H.hi - H.lo) * 2 ^ (D + 21) + H.hi * 2 ^ 26) := by
    rw [left_eq, left_eq, Nat.add_eq, Nat.add_eq, Nat.add_eq, Nat.sub_eq]
  rw [e₁, force_eq, force_eq, force_eq, bind_eq, e₂, Nat.add_eq, Nat.add_eq, Nat.mul_eq, Nat.mul_eq]

theorem layerSum_step {D W : ℕ} {h : Span} {η : ℝ} (hh : h.Holds D η) (k : ℕ → ℕ → ℕ → ℕ)
    {V V' : ℕ → ℕ → ℝ} (hV : ∀ b q, V b q ≤ 2 ^ 21) (hV' : ∀ b q, V' b q ≤ 2 ^ 21) :
    ∀ (l : List Layer) (b : ℕ) (H : Span) (p n e : ℕ), H.Holds D (η ^ b) →
      (∀ i < l.length, LowerDigits W D (2 ^ 26) (l.getD i ⟨0, 0⟩).pos (V (b + i)) ∧
        LowerDigits W D (2 ^ 26) (l.getD i ⟨0, 0⟩).neg (V' (b + i))) →
      LowerDigits W (D + D) e p (fun q => ∑ i ∈ range b, η ^ i * V i q) →
      LowerDigits W (D + D) e n (fun q => ∑ i ∈ range b, η ^ i * V' i q) →
      ∃ p' n' e' : ℕ, layerSum D h k l H p n e = k p' n' e' ∧
        LowerDigits W (D + D) e' p' (fun q => ∑ i ∈ range (b + l.length), η ^ i * V i q) ∧
        LowerDigits W (D + D) e' n' (fun q => ∑ i ∈ range (b + l.length), η ^ i * V' i q)
  | [], b, H, p, n, e, _, _, hp, hn => ⟨p, n, e, rfl, hp, hn⟩
  | L :: l, b, H, p, n, e, hH, hl, hp, hn => by
    have h₀ := hl 0 (Nat.succ_pos _)
    rw [layerSum_cons]
    have h₁ := hp.step h₀.1 hH fun q _ => hV _ q
    have h₂ := hn.step h₀.2 hH fun q _ => hV' _ q
    simp only [add_zero, ← sum_range_succ] at h₁ h₂
    obtain ⟨p', n', e', h₃, h₄, h₅⟩ := layerSum_step hh k hV hV' l (b + 1) (H.mul D h) _ _ _
      (by rw [pow_succ]; exact hH.mul hh)
      (fun i hi => by
        have := hl (i + 1) (Nat.succ_lt_succ hi)
        rwa [List.getD_cons_succ, show b + (i + 1) = b + 1 + i by omega] at this) h₁ h₂
    rw [show b + 1 + l.length = b + (L :: l).length by rw [List.length_cons]; omega] at h₄ h₅
    exact ⟨p', n', e', h₃, h₄, h₅⟩

theorem split_value_le {b k : ℕ} (hk : k < 150) (hb : b < 12) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr₁ : r ≤ 1) : value (split b k).1 r ≤ 2 ^ 21 ∧ value (split b k).2 r ≤ 2 ^ 21 := by
  obtain ⟨-, -, -, h⟩ := entry_ok hk hb
  constructor
  · refine (value_le_size hr₀ hr₁ _).trans ?_
    have : size (split b k).1 ≤ 2 ^ 21 := by omega
    exact_mod_cast this
  · refine (value_le_size hr₀ hr₁ _).trans ?_
    have : size (split b k).2 ≤ 2 ^ 21 := by omega
    exact_mod_cast this

/-- **The values of all polynomials of the table**, positive and negative parts. -/
theorem layerSum_sound {D W : ℕ} {r η : ℝ} {L : List Layer} {h : Span} (hL : LayersHold D W r L)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hh : h.Holds D η) (k : ℕ → ℕ → ℕ → ℕ) :
    ∃ p n e : ℕ, layerSum D h k L (Span.one D) 0 0 0 = k p n e ∧
      LowerDigits W (D + D) e p (fun q => positivePart (149 - q) r η) ∧
      LowerDigits W (D + D) e n (fun q => negativePart (149 - q) r η) := by
  let V (f : Split → List (ℕ × ℕ)) (b q : ℕ) : ℝ :=
    if b < 12 then value (f (split b (149 - q))) r else 0
  have hV₁ : ∀ b q, V (fun s => s.1) b q ≤ 2 ^ 21 := fun b q => by
    change (if b < 12 then _ else (0 : ℝ)) ≤ _
    split_ifs with hb
    · exact (split_value_le (by omega) hb hr₀ hr₁).1
    · positivity
  have hV₂ : ∀ b q, V (fun s => s.2) b q ≤ 2 ^ 21 := fun b q => by
    change (if b < 12 then _ else (0 : ℝ)) ≤ _
    split_ifs with hb
    · exact (split_value_le (by omega) hb hr₀ hr₁).2
    · positivity
  have hzero : LowerDigits W (D + D) ((0 : ℕ) : ℝ) 0 (fun _ => 0) :=
    ⟨fun _ => 0, by simp [packFun], fun q _ => by simp⟩
  obtain ⟨p, n, e, h₁, h₂, h₃⟩ := layerSum_step (W := W) (V := V fun s => s.1)
    (V' := V fun s => s.2) hh k hV₁ hV₂ L 0 (Span.one D) 0 0 0 (by simpa using Span.one_holds D)
    (fun i hi => by
      rw [hL.1] at hi
      obtain ⟨p, n, h₁, h₂, h₃⟩ := hL.2 i hi
      rw [zero_add]
      refine ⟨⟨p, h₁, fun q hq => ?_⟩, ⟨n, h₂, fun q hq => ?_⟩⟩
      · simpa only [V, hi, ite_true] using (h₃ q hq).1
      · simpa only [V, hi, ite_true] using (h₃ q hq).2)
    (by simpa using hzero) (by simpa using hzero)
  rw [hL.1, zero_add] at h₂ h₃
  have e₁ (f : Split → List (ℕ × ℕ)) (q : ℕ) : ∑ i ∈ range 12, η ^ i * V f i q =
      ∑ i ∈ range 12, η ^ i * value (f (split i (149 - q))) r :=
    sum_congr rfl fun i hi => by simp only [V, mem_range.mp hi, ite_true]
  simp only [e₁] at h₂ h₃
  exact ⟨p, n, e, h₁, h₂, h₃⟩

theorem part_le {k : ℕ} (hk : k < 150) {r η : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hη₀ : 0 ≤ η)
    (hη₁ : η ≤ 3) : positivePart k r η ≤ 2 ^ 40 ∧ negativePart k r η ≤ 2 ^ 40 := by
  have h (f : Split → List (ℕ × ℕ)) (hf : ∀ b < 12, value (f (split b k)) r ≤ 2 ^ 21) :
      ∑ b ∈ range 12, η ^ b * value (f (split b k)) r ≤ 2 ^ 40 := by
    calc _ ≤ ∑ b ∈ range 12, (3 : ℝ) ^ b * 2 ^ 21 := sum_le_sum fun b hb =>
          mul_le_mul (pow_le_pow_left₀ hη₀ hη₁ b) (hf b (mem_range.mp hb)) (value_nonneg hr₀ _)
            (by positivity)
      _ ≤ 2 ^ 40 := by norm_num [sum_range_succ]
  exact ⟨h (fun s => s.1) fun b hb => (split_value_le hk hb hr₀ hr₁).1,
    h (fun s => s.2) fun b hb => (split_value_le hk hb hr₀ hr₁).2⟩

end QED.FourLoop.SetFourA.Num.NodeTable
end
