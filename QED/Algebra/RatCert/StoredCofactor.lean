/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RatCert.Stored
import Lean.Elab.Tactic.Omega

/-!
# Stored labels: the cofactors
-/

@[expose] public section

namespace QED.Algebra.RatCert.Replay

open Finset
open QED.Algebra.RowCert (Pol2 ev)

/-- Each factor position occupies five bits. -/
private theorem cof_place (i : ℕ) : (2 : ℕ) ^ (5 * i) = 32 ^ i := by
  rw [pow_mul]
  rfl

/-- The leading power is at most fifteen, and the tail fits below its position. -/
private theorem cof_order_step {i k v b : ℕ} {l : Cofactor}
    (h : cofactorOrdered (.c ⟨i, k, v, b⟩ l) = true) : cofactorOrdered l = true ∧ k ≤ 15 ∧
        cofactorPowers l < 32 ^ i := by
  change lazyAnd (Nat.ble (cofactorPowers l + 1) ((1 - (k >>> 4)) * 2 ^ (5 * i))) (cofactorOrdered
      l) = true at h
  simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.shiftRight_eq_div_pow,
    show (2 : ℕ) ^ 4 = 16 by rfl, cof_place] at h
  obtain ⟨hunit, hl⟩ := h
  have hk : k / 16 = 0 := by
    by_contra hnonzero
    have hzero : 1 - k / 16 = 0 := by omega
    rw [hzero, zero_mul] at hunit
    omega
  rw [hk, Nat.sub_zero, one_mul] at hunit
  exact ⟨hl, by omega, hunit⟩

/-- The encoded cofactor adds a single shifted power to its tail. -/
private theorem cof_encoding_cons (i k v b : ℕ) (l : Cofactor) :
    cofactorPowers (.c ⟨i, k, v, b⟩ l) = k * 32 ^ i + cofactorPowers l := by
  change (k <<< (5 * i)) + cofactorPowers l = _
  rw [Nat.shiftLeft_eq, cof_place]

/-- An encoded value below `32 ^ m` has zero digits at all positions from `m` on. -/
private theorem cof_prod_truncate {M : Type*} [CommMonoid M] (a : ℕ → M) {e m n : ℕ}
    (he : e < 32 ^ m) (hmn : m ≤ n) :
    (∏ j ∈ range n, a j ^ (e / 32 ^ j % 32)) = ∏ j ∈ range m, a j ^ (e / 32 ^ j % 32) := by
  symm
  refine Finset.prod_subset (Finset.range_mono hmn) ?_
  intro j _ hj
  have hmj : m ≤ j := Nat.le_of_not_gt fun h => hj (Finset.mem_range.mpr h)
  have hdiv : e / 32 ^ j = 0 :=
    Nat.div_eq_of_lt (he.trans_le (Nat.pow_le_pow_right (by decide : 0 < 32) hmj))
  rw [hdiv, Nat.zero_mod, pow_zero]

/-- A term shifted to position `i` leaves the digits below `i` intact. -/
private theorem cof_digit_below {i j k e : ℕ} (hji : j < i) :
    (k * 32 ^ i + e) / 32 ^ j % 32 = e / 32 ^ j % 32 := by
  let d := i - (j + 1)
  have hi : i = j + 1 + d := by dsimp [d]; omega
  have hmul : k * (32 : ℕ) ^ i = (k * 32 ^ d * 32) * 32 ^ j := by
    calc
      _ = k * 32 ^ (j + 1 + d) := congrArg (fun n => k * (32 : ℕ) ^ n) hi
      _ = _ := by rw [pow_add, pow_succ]; ac_rfl
  rw [hmul, Nat.add_comm _ e, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
    Nat.add_mul_mod_self_right]

/-- A leading digit with a bounded tail splits the decoded product at its position. -/
private theorem cof_prod_cons {M : Type*} [CommMonoid M] (a : ℕ → M) {i k e m : ℕ}
    (he : e < 32 ^ i) (hk : k < 32) (him : i < m) :
    (∏ j ∈ range m, a j ^ ((k * 32 ^ i + e) / 32 ^ j % 32)) =
      a i ^ k * ∏ j ∈ range i, a j ^ (e / 32 ^ j % 32) := by
  have hsum : k * 32 ^ i + e < 32 ^ (i + 1) := by
    calc
      _ < (k + 1) * 32 ^ i := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left he _
      _ ≤ _ := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hk
  have htop : (k * 32 ^ i + e) / 32 ^ i % 32 = k := by
    rw [Nat.add_comm _ e, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt he, Nat.zero_add, Nat.mod_eq_of_lt hk]
  rw [cof_prod_truncate a hsum (Nat.succ_le_of_lt him), Finset.prod_range_succ_comm, htop]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [cof_digit_below (Finset.mem_range.mp hj)]

/-- Negating a polynomial preserves its multiplication bounds. -/
private theorem cof_fac_neg {q : Pol2} {b dz de : ℕ} (h : Fac q b dz de) : Fac (-q) b dz de := by
  intro f B s t hf
  have hq := h hf
  have hmul : (-q) * f = -(q * f) := neg_mul q f
  rw [hmul]
  refine ⟨fun i j => ?_, fun i j hi => ?_, fun i j hj => ?_⟩
  · rw [RowCert.co_neg, abs_neg]
    exact hq.abs i j
  · rw [RowCert.co_neg, hq.degx i j hi, neg_zero]
  · rw [RowCert.co_neg, hq.degy i j hj, neg_zero]

/-- The stored monomial value uses the same evaluation point as `ShortPoly.ev`. -/
private theorem cof_mo_value (c : DigitClass) (l : ShortPoly) :
    ev ((2 : ℤ) ^ c.w) (2 ^ (c.w * c.nz)) l.pol = (shortPolyValue c l : ℤ) := by
  rcases c with ⟨w, nz⟩
  exact ShortPoly.ev ⟨w, nz, 0, 0, 0, 0, 0, 0⟩ l

/-- An accepted power supplies its size bounds and its integer evaluation. -/
private theorem cof_power_sound {Fs : ℕ → Factor} {c : DigitClass} {i k v b : ℕ}
    (h : checkPower Fs c ⟨i, k, v, b⟩ = true) :
    1 ≤ k ∧ b ≤ 4096 ∧ (Fs i).dz ≤ 255 ∧ (Fs i).de ≤ 255 ∧
      Fac ((Fs i).pol ^ k) (2 ^ b) (k * (Fs i).dz) (k * (Fs i).de) ∧
      ev ((2 : ℤ) ^ c.w) (2 ^ (c.w * c.nz)) ((Fs i).pol ^ k) = (v : ℤ) := by
  change checkPower (fun _ => Fs i) c ⟨i, k, v, b⟩ = true at h
  generalize Fs i = F at h ⊢
  rcases F with ⟨p, n, dz, de⟩
  change lazyAnd (lazyAnd (lazyAnd (Nat.ble 1 k) (Nat.ble b 4096))
      (lazyAnd (Nat.ble dz 255) (Nat.ble de 255)))
    (lazyAnd (lazyAnd (degreesLe p dz de) (degreesLe n dz de))
      (lazyAnd (Nat.beq ((shortPolyValue c p - shortPolyValue c n) ^ k) v)
        (lazyAnd (Nat.ble (shortPolyValue c n) (shortPolyValue c p))
          (Nat.ble ((shortPolySum p + shortPolySum n) ^ k) (2 ^ b))))) = true at h
  simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨hk, hb⟩, hdz, hde⟩, ⟨hp, hn⟩, hv, hle, hnorm⟩
  have hpFac : Fac p.pol (shortPolySum p) dz de := ShortPoly.fac hp
  have hnFac : Fac n.pol (shortPolySum n) dz de := ShortPoly.fac hn
  have hfactor : Fac (p.pol - n.pol) (shortPolySum p + shortPolySum n) dz de := by
    rw [sub_eq_add_neg]
    exact hpFac.add (cof_fac_neg hnFac)
  refine ⟨hk, hb, hdz, hde, (hfactor.pow k).mono hnorm le_rfl le_rfl, ?_⟩
  change ev _ _ ((p.pol - n.pol) ^ k) = (v : ℤ)
  rw [map_pow, map_sub, cof_mo_value c p, cof_mo_value c n, ← Int.ofNat_sub hle, ← Nat.cast_pow, hv]

/-- The three packed contributions of a power add to the bounds of the cofactor. -/
private theorem cof_power_packed (Fs : ℕ → Factor) (i k v b : ℕ) :
    powerBounds Fs ⟨i, k, v, b⟩ = b + 2 ^ 20 * (k * (Fs i).dz) + 2 ^ 40 * (k * (Fs i).de) := by
  change powerBounds (fun _ => Fs i) ⟨i, k, v, b⟩ = _
  generalize Fs i = F
  rcases F with ⟨p, n, dz, de⟩
  change b + (((dz * k) <<< 20) + ((de * k) <<< 40)) =
    b + 2 ^ 20 * (k * dz) + 2 ^ 40 * (k * de)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  ac_rfl

/-- Soundness up to any digit position, with bounds proportional to the number of positions. -/
private theorem cof_sound_at (Fs : ℕ → Factor) (c : DigitClass) (f : Cofactor) (m : ℕ)
    (hok : checkCofactor Fs c f = true) (horder : cofactorOrdered f = true) (hcode : cofactorPowers
        f < 32 ^ m) :
    ∃ q : Pol2, ∃ b dz de : ℕ, b ≤ (m + 1) * 4096 ∧
      dz ≤ m * (15 * 255) ∧ de ≤ m * (15 * 255) ∧
      cofactorBounds Fs f = b + 2 ^ 20 * dz + 2 ^ 40 * de ∧ Fac q (2 ^ b) dz de ∧
      ev ((2 : ℤ) ^ c.w) (2 ^ (c.w * c.nz)) q = (cofactorValue f : ℤ) ∧
      ∀ x y : ℂ, ev x y q = (cofactorInteger f : ℂ) *
        ∏ j ∈ range m, ev x y (Fs j).pol ^ (cofactorPowers f / 32 ^ j % 32) := by
  induction f generalizing m with
  | o r b =>
    change lazyAnd (Nat.ble b 4096) (Nat.ble r (2 ^ b)) = true at hok
    simp only [lazyAnd_eq, Bool.and_eq_true, Nat.ble_eq] at hok
    have hfac : Fac (r : Pol2) r 0 0 := by simpa using Fac.intCast (r : ℤ)
    refine ⟨(r : Pol2), b, 0, 0, ?_, Nat.zero_le _, Nat.zero_le _, ?_,
      hfac.mono hok.2 le_rfl le_rfl, ?_, ?_⟩
    · omega
    · change b = b + 2 ^ 20 * 0 + 2 ^ 40 * 0
      simp
    · change ev _ _ (r : Pol2) = (r : ℤ)
      exact map_natCast _ _
    · intro x y
      change ev x y (r : Pol2) =
        (r : ℂ) * ∏ j ∈ range m, ev x y (Fs j).pol ^ ((0 : ℕ) / 32 ^ j % 32)
      simp
  | c p l ih =>
    rcases p with ⟨i, k, v, b⟩
    change lazyAnd (checkPower Fs c ⟨i, k, v, b⟩) (checkCofactor Fs c l) = true at hok
    simp only [lazyAnd_eq, Bool.and_eq_true] at hok
    obtain ⟨hk, hb, hdz, hde, hfac, hval⟩ := cof_power_sound hok.1
    obtain ⟨hl, hkmax, htail⟩ := cof_order_step horder
    rw [cof_encoding_cons] at hcode
    have hi : i < m := by
      apply Nat.lt_of_not_ge
      intro hmi
      have hexp : (32 : ℕ) ^ m ≤ 32 ^ i := Nat.pow_le_pow_right (by decide) hmi
      have hmul : (32 : ℕ) ^ i ≤ k * 32 ^ i := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (32 ^ i) hk
      exact (not_lt_of_ge (hexp.trans (hmul.trans (Nat.le_add_right _ _)))) hcode
    obtain ⟨q, b', dz, de, hb', hdz', hde', hpack, hfac', hclass, hcomplex⟩ := ih i hok.2 hl htail
    refine ⟨(Fs i).pol ^ k * q, b + b', k * (Fs i).dz + dz, k * (Fs i).de + de,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · have hprod := Nat.mul_le_mul hkmax hdz
      omega
    · have hprod := Nat.mul_le_mul hkmax hde
      omega
    · change powerBounds Fs ⟨i, k, v, b⟩ + cofactorBounds Fs l = _
      rw [cof_power_packed, hpack]
      simp only [Nat.mul_add]
      ac_rfl
    · rw [pow_add]
      exact hfac.mul hfac'
    · change ev _ _ ((Fs i).pol ^ k * q) = ((v * cofactorValue l : ℕ) : ℤ)
      rw [map_mul, hval, hclass, Nat.cast_mul]
    · intro x y
      change ev x y ((Fs i).pol ^ k * q) = (cofactorInteger l : ℂ) *
        ∏ j ∈ range m, ev x y (Fs j).pol ^ (cofactorPowers (.c ⟨i, k, v, b⟩ l) / 32 ^ j % 32)
      rw [map_mul, map_pow, hcomplex, cof_encoding_cons,
        cof_prod_cons (fun j => ev x y (Fs j).pol) htail (by omega : k < 32) hi]
      ac_rfl

/-- An accepted cofactor has the stated multiplication bounds and evaluations. -/
theorem cofactorSound : CofactorSound := by
  intro Fs c f hok horder hcode
  have hcode' : cofactorPowers f < (32 : ℕ) ^ 64 := by
    rw [← cof_place 64, show (5 : ℕ) * 64 = 320 by decide]
    exact hcode
  obtain ⟨q, b, dz, de, hb, hdz, hde, hpack, hfac, hval, hden⟩ :=
    cof_sound_at Fs c f 64 hok horder hcode'
  exact ⟨q, b, dz, de, hb.trans (by decide), hdz.trans (by decide), hde.trans (by decide),
    hpack, hfac, hval, hden⟩

end QED.Algebra.RatCert.Replay

end
