/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.RelationSeeds

/-!
# Relation Weights

How packed products compute the linear factors in integration-by-parts coefficients.
-/

@[expose] public section

open Finset
namespace QED.FourLoop.GroupV.Relations.RelationRowProof


/-- Sums the values of selected indices with their given natural weights. -/
def weighted (ws : List (ℕ × ℕ)) (g : ℕ → ℕ) :=
  (ws.map fun p => p.2 * g p.1).sum

/-- The weighted sum depends only on the values at the listed indices. -/
theorem weighted_congr {ws : List (ℕ × ℕ)} {g h : ℕ → ℕ}
    (hg : ∀ p ∈ ws, g p.1 = h p.1) : weighted ws g = weighted ws h :=
  congrArg List.sum (List.map_congr_left fun p hp => by rw [hg p hp])

/-- The weighted sum is monotone in the values. -/
theorem weighted_le {ws : List (ℕ × ℕ)} {g h : ℕ → ℕ}
    (hg : ∀ p ∈ ws, g p.1 ≤ h p.1) : weighted ws g ≤ weighted ws h := by
  induction ws with
  | nil => exact le_rfl
  | cons p ws ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hg _ (by simp))) (ih fun q hq => hg q (by simp
        [hq]))

private theorem weighted_mul (ws : List (ℕ × ℕ)) (g : ℕ → ℕ) (b : ℕ) :
    weighted ws (fun i => g i * b) = weighted ws g * b := by
  induction ws with
  | nil => simp [weighted]
  | cons p ws ih =>
    simp only [weighted, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_mul, mul_assoc]

private theorem weighted_add (ws : List (ℕ × ℕ)) (g h : ℕ → ℕ) :
    weighted ws (fun i => g i + h i) = weighted ws g + weighted ws h := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    simp only [weighted, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    ac_rfl

/-- The weighted sum of a constant is the sum of the weights times the constant. -/
theorem weighted_const (ws : List (ℕ × ℕ)) (c : ℕ) :
    weighted ws (fun _ => c) = (ws.map Prod.snd).sum * c := by
  have he := weighted_mul ws (fun _ => 1) c
  simpa [weighted] using he

private theorem weighted_mod {b : ℕ} {g h : ℕ → ℕ} (ws : List (ℕ × ℕ))
    (hh : ∀ p ∈ ws, g p.1 ≡ h p.1 [MOD b]) :
    weighted ws g ≡ weighted ws h [MOD b] := by
  induction ws with
  | nil => exact Nat.ModEq.refl _
  | cons p ws ih =>
    exact ((hh p (by simp)).mul_left p.2).add (ih fun q hq => hh q (by simp [hq]))

private theorem weighted_scale_le {ws : List (ℕ × ℕ)} {g : ℕ → ℕ} {b c : ℕ}
    (h : ∀ p ∈ ws, g p.1 * b ≤ c) : weighted ws g * b ≤ (ws.map Prod.snd).sum * c := by
  rw [← weighted_mul, ← weighted_const]
  exact weighted_le h

/-- Encodes the weights as shifts for extracting the source digits. -/
def factor (ws : List (ℕ × ℕ)) : ℕ := weighted ws (fun i => 2 ^ (104 - 8 * i))
/-- Evaluates the weighted contributions from the positive exponent word. -/
def upper (ws : List (ℕ × ℕ)) (x : ℕ) : ℕ := weighted ws (fun i => x / 2 ^ (16 + 8 * i))
/-- Evaluates the weighted contributions from the negative exponent word. -/
def lower (ws : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  weighted ws (fun i => x % 2 ^ (16 + 8 * i) * 2 ^ (104 - 8 * i))

/-- The product of a number with the encoded factor is the upper contributions times `2 ^ 120`
plus the lower ones. -/
theorem factor_split (ws : List (ℕ × ℕ)) (h : ∀ p ∈ ws, p.1 < 14) (x : ℕ) :
    x * factor ws = upper ws x * 2 ^ 120 + lower ws x := by
  rw [factor, mul_comm x, ← weighted_mul, upper, ← weighted_mul, lower, ← weighted_add]
  apply weighted_congr
  intro p hp
  have hj := h p hp
  rw [mul_comm (2 ^ _), ← show
    2 ^ (16 + 8 * p.1) * 2 ^ (104 - 8 * p.1) = (2 : ℕ) ^ 120 by rw [← pow_add]; congr 1; omega,
    ← mul_assoc, mul_comm (_ / _), ← add_mul, Nat.div_add_mod]

/-- If the weights add up to at most `32` and `x` is below `2 ^ 175`, then the upper
contributions are at most `2 ^ 164`. -/
theorem upper_bound {ws : List (ℕ × ℕ)} {x : ℕ}
    (hw : (ws.map Prod.snd).sum ≤ 32) (hx : x < 2 ^ 175) :
    upper ws x ≤ 2 ^ 164 := by
  calc
    upper ws x ≤ weighted ws (fun _ => 2 ^ 159) := by
      apply weighted_le
      intro p hp
      apply Nat.le_of_lt
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have hm : (2 : ℕ) ^ 16 ≤ 2 ^ (16 + 8 * p.1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have he := Nat.mul_le_mul_left (2 ^ 159) hm
      rw [← pow_add] at he
      exact hx.trans_le he
    _ ≤ 2 ^ 164 := by
      rw [weighted_const, show (2 : ℕ) ^ 164 = 32 * 2 ^ 159 by
        rw [show 164 = 5 + 159 by rfl, pow_add]; rfl]
      exact Nat.mul_le_mul_right _ hw

private theorem header_div (v : ℕ → ℕ) (H : ℕ) :
    (bytes v + H * 2 ^ 128) / 2 ^ 16 = pack 8 14 v + H * 2 ^ (8 * 14) := by
  unfold bytes
  rw [show (2 : ℕ) ^ 128 = 2 ^ (8 * 14) * 2 ^ 16 by rw [← pow_add],
    ← mul_assoc, ← add_mul, Nat.mul_div_cancel _ (by positivity)]

private theorem header_mod {v : ℕ → ℕ} (H : ℕ) (h : ∀ j < 14, v j < 256) {j : ℕ} (hj : j ≤ 14) :
    (bytes v + H * 2 ^ 128) % 2 ^ (16 + 8 * j) = pack 8 j v * 2 ^ 16 := by
  unfold bytes
  rw [show (2 : ℕ) ^ 128 = 2 ^ (8 * 14) * 2 ^ 16 by rw [← pow_add],
    ← mul_assoc, ← add_mul, Nat.add_comm 16, pow_add, Nat.mul_mod_mul_right]
  congr 1
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _),
    add_zero, Nat.mod_mod, pack_cut hj v (fun i hi => h i (by omega))]

private theorem header_byte {v : ℕ → ℕ} (H : ℕ) (h : ∀ j < 14, v j < 256) {j : ℕ} (hj : j < 14) :
    (bytes v + H * 2 ^ 128) / 2 ^ (16 + 8 * j) % 256 = v j := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, header_div]
  obtain ⟨i, hi⟩ : ∃ i, 8 * 14 = 8 * j + i + 8 := ⟨8 * (14 - j - 1), by omega⟩
  rw [hi, pow_add, pow_add]
  rw [show H * (2 ^ (8 * j) * 2 ^ i * 2 ^ 8) = (H * 2 ^ i * 2 ^ 8) * 2 ^ (8 * j) by ring,
    Nat.add_mul_div_right _ _ (by positivity),
    show H * 2 ^ i * 2 ^ 8 = H * 2 ^ i * 256 by rfl, Nat.add_mul_mod_self_right]
  exact digit_pack h hj

/-- The lowest byte of the upper contributions is the weighted sum of the exponent bytes. -/
theorem upper_mod {ws : List (ℕ × ℕ)} (h : ∀ p ∈ ws, p.1 < 14)
    (hw : (ws.map Prod.snd).sum ≤ 32) {v : ℕ → ℕ} (hv : ∀ j < 14, v j ≤ 7) (H : ℕ) :
    upper ws (bytes v + H * 2 ^ 128) % 256 = weighted ws v := by
  have he := weighted_mod (b := 256) (g := fun j => (bytes v + H * 2 ^ 128) / 2 ^ (16 + 8 * j)) (h
      := v) ws fun p hp =>
    show _ % 256 = v p.1 % 256 from
      (header_byte H (fun j hj => (hv j hj).trans_lt (by decide : 7 < 256)) (h p hp)).trans
        (Nat.mod_eq_of_lt ((hv _ (h p hp)).trans_lt (by decide : 7 < 256))).symm
  unfold Nat.ModEq at he
  have hV : weighted ws v ≤ 32 * 7 :=
    (weighted_le fun p hp => hv _ (h p hp)).trans (by
      rw [weighted_const]
      exact Nat.mul_le_mul_right _ hw)
  rwa [Nat.mod_eq_of_lt (hV.trans_lt (by decide))] at he

/-- The lower contributions of bytes at most `7` with total weight at most `32` are bounded by
`224 * 2 ^ 120 / 255`. -/
theorem lower_bound {ws : List (ℕ × ℕ)} (h : ∀ p ∈ ws, p.1 < 14)
    (hw : (ws.map Prod.snd).sum ≤ 32) {v : ℕ → ℕ} (hv : ∀ j < 14, v j ≤ 7) (H : ℕ) :
    lower ws (bytes v + H * 2 ^ 128) * 255 ≤ 224 * 2 ^ 120 := by
  have hl (j : ℕ) (hj : j < 14) :
      pack 8 j v * 255 ≤ 7 * (2 ^ (8 * j)) := by
    have hm : pack 8 j v ≤ pack 8 j (fun _ => 7) := by
      exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hv _ ((mem_range.mp hi).trans hj))
    rw [← ones_mul_pack (by decide)] at hm
    have hn := Nat.mul_le_mul_right 255 hm
    have ho : ones 8 j * 255 ≤ 2 ^ (8 * j) := by
      change (2 ^ (8 * j) - 1) / 255 * 255 ≤ _
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    calc
      _ ≤ ones 8 j * 7 * 255 := hn
      _ = 7 * (ones 8 j * 255) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ho
  have hz (j : ℕ) (hj : j < 14) :
      ((bytes v + H * 2 ^ 128) % 2 ^ (16 + 8 * j) * 2 ^ (104 - 8 * j)) * 255 ≤ 7 * 2 ^ 120 := by
    rw [header_mod H (fun j hj => (hv j hj).trans_lt (by decide : 7 < 256)) (by omega)]
    have he : (2 : ℕ) ^ (8 * j) * (2 ^ 16 * 2 ^ (104 - 8 * j)) = 2 ^ 120 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      _ = (pack 8 j v * 255) * (2 ^ 16 * 2 ^ (104 - 8 * j)) := by ring
      _ ≤ (7 * 2 ^ (8 * j)) * (2 ^ 16 * 2 ^ (104 - 8 * j)) := Nat.mul_le_mul_right _ (hl j hj)
      _ = _ := by rw [mul_assoc, he]
  exact (weighted_scale_le fun p hp => hz _ (h p hp)).trans (by
    rw [show (224 : ℕ) = 32 * 7 by rfl, mul_assoc]
    exact Nat.mul_le_mul_right _ hw)

end QED.FourLoop.GroupV.Relations.RelationRowProof
