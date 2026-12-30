/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.PackedRegions

/-! # One contribution: the test of a block, a factor, a key

* `ready_spec`: what the test `ready` says about a block;
* `scale_spec`: the lanes with a factor `p - r`;
* `move_up`, `move_down`: a number is added to all keys, or taken away;
* `code_lt`: the bound that makes a test for each copy unnecessary. -/

@[expose] public section

open Finset Polynomial QED.FourLoop.LineTrace.Packed
open QED.FourLoop.GroupV.Relations.MoveRowProof

namespace QED.FourLoop.LineTrace.PackedSound
open PackedTest (Blk NL Reg KB)

theorem E_pos : 0 < PackedTest.E := by decide
/-- the code has 35 bits, and there is a guard bit above it -/
theorem code_room : PackedTest.E + 35 ≤ PackedTest.K - 1 := by decide

attribute [local irreducible] PackedTest.w PackedTest.V PackedTest.K PackedTest.E PackedTest.bd
    PackedTest.offs PackedTest.high

/-- Without a common bit the sum is the "or". -/
theorem add_of_land {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Nat.zero_add, Nat.zero_or]
    · have h1 : a / 2 &&& b / 2 = 0 := by rw [← Nat.and_div_two, h]
      have h2 : a % 2 &&& b % 2 = 0 := by
        have := Nat.and_mod_two_pow (a := a) (b := b) (n := 1)
        rw [pow_one, h] at this
        exact this.symm
      have h3 := ih (a / 2) (by omega) h1
      have h4 : (a ||| b) / 2 = a / 2 ||| b / 2 := Nat.or_div_two
      have h5 : (a ||| b) % 2 = a % 2 ||| b % 2 := by
        have := Nat.or_mod_two_pow (a := a) (b := b) (n := 1)
        rwa [pow_one] at this
      have h6 : a % 2 ||| b % 2 = a % 2 + b % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with e | e <;> rcases Nat.mod_two_eq_zero_or_one b with
            e' | e' <;>
          rw [e, e'] at h2 ⊢ <;> first | rfl | exact absurd h2 (by decide)
      omega

/-- What the test `ready` says about a block: the lanes fit, the bits `f` of the code are free in
all lanes, and so are the two guard bits. -/
structure Ready (f n x : ℕ) : Prop where
  lt : x < 2 ^ (PackedTest.w * n)
  free : ∀ i, key (lane x i) &&& (f * 2 ^ PackedTest.E) = 0
  exps : ∀ i, (key (lane x i)).testBit (PackedTest.E - 1) = false
  small : ∀ i, key (lane x i) < 2 ^ (PackedTest.K - 1)

theorem and_or_zero {c a b : ℕ} (h : c &&& (a ||| b) = 0) : c &&& a = 0 ∧ c &&& b = 0 := by
  rw [Nat.and_or_distrib_left] at h
  exact Nat.or_eq_zero_iff.mp h

theorem testBit_of_land {c i : ℕ} (h : c &&& 2 ^ i = 0) : c.testBit i = false := by
  have := congrArg (fun y => y.testBit i) h
  simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this

theorem ready_spec {N f c n x : ℕ} (hf : f < 2 ^ 35) (hn : n ≤ N) (h : PackedTest.ready N f c n x =
    true) :
    c < 2 ^ 35 ∧ Ready f n x := by
  change PackedTest.cif (Nat.beq (x >>> PackedTest.len n) 0) (PackedTest.cif (Nat.beq (c >>> 35) 0)
      (Nat.beq (x &&& (PackedTest.U N *
    ((((f <<< PackedTest.E) + (1 <<< (PackedTest.E - 1))) + (1 <<< (PackedTest.K - 1))) <<<
        PackedTest.V))) 0) false) false = true at h
  obtain ⟨h1, h⟩ := cif_true h
  obtain ⟨hc, h2⟩ := cif_true h
  rw [Nat.beq_eq] at h1 h2 hc
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at hc
  refine ⟨hc.resolve_left (by norm_num), ?_⟩
  have hx : x < 2 ^ (PackedTest.w * n) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h1
    rw [mul_comm]
    exact h1.resolve_left (by positivity)
  let b := f * 2 ^ PackedTest.E + 2 ^ (PackedTest.E - 1)
  have he : 2 ^ (PackedTest.E - 1) < 2 ^ PackedTest.E := Nat.pow_lt_pow_right (by norm_num)
      (by have := E_pos; omega)
  have hb : b < 2 ^ (PackedTest.K - 1) := by
    calc b < f * 2 ^ PackedTest.E + 2 ^ PackedTest.E := Nat.add_lt_add_left he _
      _ = (f + 1) * 2 ^ PackedTest.E := by ring
      _ ≤ 2 ^ 35 * 2 ^ PackedTest.E := Nat.mul_le_mul_right _ hf
      _ = 2 ^ (PackedTest.E + 35) := by rw [pow_add, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right two_pos code_room
  have hK : 2 ^ PackedTest.K = 2 ^ (PackedTest.K - 1) + 2 ^ (PackedTest.K - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel K_pos]
  have hT : ((((f <<< PackedTest.E) + (1 <<< (PackedTest.E - 1))) + (1 <<< (PackedTest.K - 1))) <<<
      PackedTest.V) =
      ((f * 2 ^ PackedTest.E ||| 2 ^ (PackedTest.E - 1)) ||| 2 ^ (PackedTest.K - 1)) *
          2 ^ PackedTest.V := by
    have a1 := Nat.two_pow_add_eq_or_of_lt he f
    have a2 := Nat.two_pow_add_eq_or_of_lt hb 1
    rw [mul_comm] at a1
    rw [mul_one] at a2
    simp only [Nat.shiftLeft_eq, one_mul]
    rw [← a1, Nat.or_comm, ← a2, Nat.add_comm (2 ^ (PackedTest.K - 1))]
  have hTlt : ((f * 2 ^ PackedTest.E ||| 2 ^ (PackedTest.E - 1)) ||| 2 ^ (PackedTest.K - 1)) *
      2 ^ PackedTest.V < 2 ^ PackedTest.w := by
    rw [← hT]
    simp only [Nat.shiftLeft_eq, one_mul]
    have := mk_lt (k := b + 2 ^ (PackedTest.K - 1)) (v := 0) (by omega) (by positivity)
    rwa [add_zero] at this
  have hz (i : ℕ) (hi : ¬ i < n) : key (lane x i) = 0 := by
    rw [lane, (lt_iff_lanes w_pos).mp hx i (by omega), key_zero]
  have hkey (i : ℕ) : key (lane x i) &&& ((f * 2 ^ PackedTest.E ||| 2 ^ (PackedTest.E - 1)) |||
      2 ^ (PackedTest.K - 1)) = 0 := by
    by_cases hi : i < n
    · have h3 := congrArg (fun y => lane y i) h2
      rw [hT] at h3
      change lane (x &&& _) i = lane 0 i at h3
      rw [lane, lane, digit_land, digit_zero, U_eq, lane_ones_mul w_pos hTlt,
          ite_eq_left (by omega), and_shift,
        Nat.mul_eq_zero] at h3
      exact h3.resolve_right (by positivity)
    · rw [hz i hi, Nat.zero_and]
  refine ⟨hx, fun i => ((and_or_zero (and_or_zero (hkey i)).1)).1,
    fun i => testBit_of_land (and_or_zero (and_or_zero (hkey i)).1).2, fun i => ?_⟩
  have h4 := testBit_of_land (and_or_zero (hkey i)).2
  have h5 := key_lt (digit_lt x i)
  refine Nat.lt_pow_two_of_testBit _ fun t ht => ?_
  rcases Nat.eq_or_lt_of_le ht with rfl | ht
  · exact h4
  · exact Nat.testBit_lt_two_pow (h5.trans_le (Nat.pow_le_pow_right two_pos (by omega)))

/-- **The lanes `y` are the lanes `x` with the factor `p - r`.** -/
structure Scaled (p r n x y : ℕ) : Prop where
  lt : y < 2 ^ (PackedTest.w * n)
  key : ∀ i, key (lane y i) = key (lane x i)
  zero : ∀ i, value (lane x i) = 0 → value (lane y i) = 0
  mul : ∀ i, (value (lane y i) + value (lane x i) * r) % 2 ^ PackedTest.V = value (lane x i) *
      p % 2 ^ PackedTest.V

theorem scale_spec {N p r n x : ℕ} (hp : p < 2 ^ 66) (hr : r < 2 ^ 66) (hn : n ≤ N)
    (hx : x < 2 ^ (PackedTest.w * n)) :
    Scaled p r n x (PackedTest.scale N p r n x) := by
  have hx0 {j : ℕ} (hj : ¬ j < n) : lane x j = 0 := (lt_iff_lanes w_pos).mp hx j (by omega)
  by_cases h1 : 2 * r + p = 1
  · have hp1 : p = 1 := by omega
    have hr0 : r = 0 := by omega
    have h2 : Nat.beq (2 * r + p) 1 = true := by rw [Nat.beq_eq]; exact h1
    have h3 : PackedTest.scale N p r n x = x := by
      change PackedTest.cif (Nat.beq (2 * r + p) 1) x _ = _
      rw [h2]
    rw [h3, hp1, hr0]
    exact ⟨hx, fun _ => rfl, fun _ => id, fun i => by rw [mul_zero, mul_one, add_zero]⟩
  · let m := PackedTest.low (PackedTest.len n)
    let v := x &&& (m &&& PackedTest.VU N)
    let o := (m &&& PackedTest.U N) * 2 ^ (PackedTest.V + 66)
    let s := (v * p + o) - v * r
    have hs : PackedTest.scale N p r n x = (x - v) + (s &&& (m &&& PackedTest.VU N)) := by
      have h2 : Nat.beq (2 * r + p) 1 = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      change PackedTest.cif (Nat.beq (2 * r + p) 1) _ _ = _
      rw [h2]
      change (x - v) + (((v * p + (m &&& PackedTest.U N) <<< (PackedTest.V + 66)) - v * r) &&&
          (m &&& PackedTest.VU N)) = _
      rw [Nat.shiftLeft_eq]
    have hroom : 2 ^ (PackedTest.V + 66) + 2 ^ (PackedTest.V + 66) ≤ 2 ^ PackedTest.w := by
      rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right two_pos factor_room
    have hpos : 0 < 2 ^ (PackedTest.V + 66) := by positivity
    have hv (j : ℕ) : lane v j = value (lane x j) := by
      rw [lane_vals']; split_ifs with h
      · rfl
      · rw [hx0 (by omega), value_zero]
    have hb (c : ℕ) (hc : c < 2 ^ 66) (j : ℕ) : value (lane x j) * c < 2 ^ (PackedTest.V + 66) := by
      calc _ ≤ 2 ^ PackedTest.V * c := Nat.mul_le_mul_right _ (value_lt _).le
        _ < 2 ^ PackedTest.V * 2 ^ 66 := Nat.mul_lt_mul_of_pos_left hc (by positivity)
        _ = _ := by rw [← pow_add]
    have hvc (c : ℕ) (hc : c < 2 ^ 66) (j : ℕ) : lane (v * c) j = value (lane x j) * c := by
      rw [lane, digit_mul w_pos fun j => ?_]
      · change lane v j * c = _; rw [hv]
      · change lane v j * c < _
        rw [hv]; have := hb c hc j; omega
    have ho (j : ℕ) : lane o j = if j < n then 2 ^ (PackedTest.V + 66) else 0 := by
      rw [lane_const (by omega)]
      split_ifs <;> first | rfl | omega
    have ha (j : ℕ) : lane (v * p + o) j = value (lane x j) * p + if j <
        n then 2 ^ (PackedTest.V + 66) else 0 := by
      rw [lane, digit_add w_pos fun j => ?_]
      · change lane _ j + lane _ j = _; rw [hvc p hp, ho]
      · change lane _ j + lane _ j < _
        rw [hvc p hp, ho]
        have := hb p hp j
        split_ifs <;> omega
    have hsl (j : ℕ) : lane s j =
        value (lane x j) * p + (if j < n then 2 ^ (PackedTest.V + 66) else 0) - value (lane x j) *
            r := by
      rw [lane, digit_sub w_pos fun j => ?_]
      · change lane _ j - lane _ j = _; rw [hvc r hr, ha]
      · change lane _ j ≤ lane _ j
        rw [hvc r hr, ha]
        have := hb r hr j
        split_ifs with h
        · omega
        · rw [hx0 h, value_zero, zero_mul]; exact Nat.zero_le _
    have hd (j : ℕ) : lane (x - v) j = key (lane x j) * 2 ^ PackedTest.V := by
      rw [lane, digit_sub w_pos fun j => ?_]
      · change lane x j - lane v j = _
        rw [hv]
        conv_lhs => rw [← key_value (lane x j)]
        rw [value_mk (value_lt _), Nat.add_sub_cancel]
      · change lane v j ≤ lane x j
        rw [hv]; exact Nat.mod_le _ _
    have hy (j : ℕ) : lane (PackedTest.scale N p r n x) j = key (lane x j) * 2 ^ PackedTest.V +
        if j < n then value (lane s j) else 0 := by
      have e (j : ℕ) : lane (x - v) j + lane (s &&& (m &&& PackedTest.VU N)) j =
          key (lane x j) * 2 ^ PackedTest.V + if j < n then value (lane s j) else 0 := by
        rw [hd, lane_vals']
        split_ifs <;> first | rfl | omega
      rw [hs, lane, digit_add w_pos fun j => ?_]
      · exact e j
      · change lane _ j + lane _ j < _
        rw [e]
        refine mk_lt (key_lt (digit_lt _ _)) ?_
        split_ifs
        · exact value_lt _
        · positivity
    have hval (j : ℕ) : (if j < n then value (lane s j) else 0) < 2 ^ PackedTest.V := by
      split_ifs
      · exact value_lt _
      · positivity
    have h66 : 2 ^ (PackedTest.V + 66) = 2 ^ 66 * 2 ^ PackedTest.V := by rw [← pow_add, add_comm]
    refine ⟨(lt_iff_lanes w_pos).mpr fun i hi => ?_, fun i => ?_, fun i h => ?_, fun i => ?_⟩
    · change lane _ i = 0
      rw [hy, hx0 (by omega), key_zero, zero_mul, ite_eq_right (by omega)]
    · rw [hy, key_mk (hval i)]
    · rw [hy, value_mk (hval i), hsl, h, zero_mul, zero_mul, zero_add, Nat.sub_zero]
      split_ifs
      · rw [h66, value, Nat.mul_mod_left]
      · rfl
    · rw [hy, value_mk (hval i), hsl]
      split_ifs with hi
      · have h2 := hb r hr i
        rw [value, Nat.mod_add_mod, Nat.sub_add_cancel (by omega), h66, Nat.add_mul_mod_self_right]
      · rw [hx0 hi, value_zero, zero_mul, zero_mul, zero_add]

/-- **The polynomial of a lane with a factor**, if the product is small. `F` is a polynomial with
the value `p - r` at `2 ^ 31`. -/
theorem Scaled.pv {p r n x y B : ℕ} {F : ℤ[X]} (h : Scaled p r n x y)
    (hF : F.eval (2 ^ PackedTest.bd) = (p : ℤ) - r) {i : ℕ}
    (hB : Bdd B 6 (F * PackedSound.pv (lane x i))) (hB' : B < 2 ^ (PackedTest.bd - 1)) :
    PackedSound.pv (lane y i) = F * PackedSound.pv (lane x i) := by
  refine Is.dec_eq bd_pos ?_ hB hB'
  have h1 : ((value (lane y i) + value (lane x i) * r : ℕ) : ZMod (2 ^ (PackedTest.bd * 7))) =
      (value (lane x i) * p : ℕ) := by
    rw [ZMod.natCast_eq_natCast_iff', ← V_eq]; exact h.mul i
  have h2 : Is PackedTest.bd 7 (value (lane x i)) (PackedSound.pv (lane x i)) := is_dec _
  rw [Is] at h2 ⊢
  rw [eval_mul, hF, Int.cast_mul, ← h2, eq_sub_of_add_eq
      (by exact_mod_cast h1 : ((value (lane y i) : ℕ) :
    ZMod (2 ^ (PackedTest.bd * 7))) + (value (lane x i) * r : ℕ) = _)]
  push_cast
  ring

/-- All lanes with a small factor. -/
theorem Scaled.sum {p r n x y B : ℕ} {F : ℤ[X]} (h : Scaled p r n x y)
    (hx : x < 2 ^ (PackedTest.w * n))
    (hF : F.eval (2 ^ PackedTest.bd) = (p : ℤ) - r)
        (hB : ∀ i, Bdd B 6 (F * PackedSound.pv (lane x i)))
    (hB' : B < 2 ^ (PackedTest.bd - 1)) (a : ℕ) : arr a y = F • arr a x := by
  rw [arr, arr, laneSum_eq (rec1_zero a) hx, laneSum_eq (rec1_zero a) h.lt, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [rec1, rec1, h.key, h.pv hF (hB i) hB', Finsupp.smul_single, smul_eq_mul]
theorem Scaled.dig {p r n x y B : ℕ} {F : ℤ[X]} (h : Scaled p r n x y)
    (hF : F.eval (2 ^ PackedTest.bd) = (p : ℤ) - r)
    (hB : ∀ i, Bdd B 6 (F * PackedSound.pv (lane x i))) (hB' : B < 2 ^ (PackedTest.bd - 1)) : Dig B
        6 y := fun i => by
  rw [h.pv hF (hB i) hB']; exact hB i

theorem Scaled.keys {p r n x y a : ℕ} (h : Scaled p r n x y) {P : ℕ → Prop} (hP : Keys P a x) : Keys
    P a y := by
  intro i hi
  rw [h.key]
  exact hP i fun h0 => hi (h.zero i h0)

/-- The lanes of `y'` are the lanes of `y`, and to each key the number `a` is added and `b` taken
away. -/
structure Moved (a b n y y' : ℕ) : Prop where
  lt : y' < 2 ^ (PackedTest.w * n)
  key : ∀ i < n, key (lane y' i) + b = key (lane y i) + a
  value : ∀ i, value (lane y' i) = value (lane y i)

theorem Moved.keys {a b c n y y' : ℕ} (h : Moved a b n y y') {P : ℕ → Prop} (hP : Keys P (c + a) y)
    :
    Keys P (c + b) y' := by
  intro i hi
  have hn : i < n := by
    by_contra hc
    rw [lane, (lt_iff_lanes w_pos).mp h.lt i (by omega)] at hi
    exact hi value_zero
  have h1 := h.key i hn
  rw [show PackedSound.key (lane y' i) + (c + b) = PackedSound.key (lane y i) + (c + a) by omega]
  rw [h.value] at hi
  exact hP i hi

theorem Moved.sum {a b c n y y' : ℕ} (h : Moved a b n y y') (hy : y < 2 ^ (PackedTest.w * n)) :
    arr (c + b) y' = arr (c + a) y := by
  rw [arr, arr, laneSum_eq (rec1_zero _) h.lt, laneSum_eq (rec1_zero _) hy]
  refine sum_congr rfl fun i hi => ?_
  have h1 := h.key i (mem_range.mp hi)
  rw [rec1, rec1, pv_congr (h.value i)]
  congr 1
  omega
theorem Moved.dig {a b n y y' B d : ℕ} (h : Moved a b n y y') (hy : Dig B d y) : Dig B d y' :=
    fun i => by
  rw [pv_congr (h.value i)]; exact hy i

/-- **A number is added to all keys.** -/
theorem move_up {N n y a : ℕ} (hn : n ≤ N) (hy : y < 2 ^ (PackedTest.w * n))
    (hk : ∀ i < n, key (lane y i) + a < 2 ^ PackedTest.K) (ha : a < 2 ^ PackedTest.K) :
    Moved a 0 n y (y + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (a * 2 ^ PackedTest.V)) := by
  have haw : a * 2 ^ PackedTest.V < 2 ^ PackedTest.w := by
    have := mk_lt (k := a) (v := 0) ha (by positivity)
    rwa [add_zero] at this
  have hl (i : ℕ) : lane (y + (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
      (a * 2 ^ PackedTest.V)) i =
      if i < n then (key (lane y i) + a) * 2 ^ PackedTest.V + value (lane y i) else 0 := by
    have e (i : ℕ) : lane y i + lane ((PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (a * 2 ^ PackedTest.V)) i =
        if i < n then (key (lane y i) + a) * 2 ^ PackedTest.V + value (lane y i) else 0 := by
      rw [lane_const haw]
      by_cases h : i < n
      · rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left h]
        conv_lhs => rw [← key_value (lane y i)]
        ring
      · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h, lane, (lt_iff_lanes w_pos).mp hy i
            (by omega)]
    rw [lane, digit_add w_pos fun i => ?_]
    · exact e i
    · change lane _ i + lane _ i < _
      rw [e]; split_ifs with h
      · exact mk_lt (hk i h) (value_lt _)
      · positivity
  refine ⟨(lt_iff_lanes w_pos).mpr fun i hi => ?_, fun i hi => ?_, fun i => ?_⟩
  · change lane _ i = 0
    rw [hl, ite_eq_right (by omega)]
  · rw [hl, ite_eq_left hi, key_mk (value_lt _), add_zero]
  · rw [hl]; split_ifs with h
    · exact value_mk (value_lt _)
    · rw [lane, (lt_iff_lanes w_pos).mp hy i (by omega)]

/-- **A number is taken away from all keys.** -/
theorem move_down {N n y b : ℕ} (hn : n ≤ N) (hy : y < 2 ^ (PackedTest.w * n)) (hk : ∀ i < n, b ≤
    key (lane y i)) :
    Moved 0 b n y (y - (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
        (b * 2 ^ PackedTest.V)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have : y = 0 := by simpa using hy
    subst this
    rw [Nat.zero_sub]
    exact ⟨by positivity, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  have hbw : b * 2 ^ PackedTest.V < 2 ^ PackedTest.w := by
    have := mk_lt (k := b) (v := 0) ((hk 0 hpos).trans_lt (key_lt (digit_lt _ _))) (by positivity)
    rwa [add_zero] at this
  have hl (i : ℕ) : lane (y - (PackedTest.low (PackedTest.len n) &&& PackedTest.U N) *
      (b * 2 ^ PackedTest.V)) i =
      if i < n then (key (lane y i) - b) * 2 ^ PackedTest.V + value (lane y i) else 0 := by
    have hv := key_value (lane y i)
    rw [lane, digit_sub w_pos fun i => ?_]
    · change lane y i - lane _ i = _
      rw [lane_const hbw]
      by_cases h : i < n
      · rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left h, Nat.sub_mul]
        have := Nat.mul_le_mul_right (2 ^ PackedTest.V) (hk i h)
        omega
      · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h, lane, (lt_iff_lanes w_pos).mp hy i
            (by omega)]
    · change lane _ i ≤ lane y i
      rw [lane_const hbw]; split_ifs with h
      · have h1 := Nat.mul_le_mul_right (2 ^ PackedTest.V) (hk i h.1)
        have h2 := key_value (lane y i)
        omega
      · exact Nat.zero_le _
  refine ⟨(lt_iff_lanes w_pos).mpr fun i hi => ?_, fun i hi => ?_, fun i => ?_⟩
  · change lane _ i = 0
    rw [hl, ite_eq_right (by omega)]
  · rw [hl, ite_eq_left hi, key_mk (value_lt _), Nat.sub_add_cancel (hk i hi), add_zero]
  · rw [hl]; split_ifs with h
    · exact value_mk (value_lt _)
    · rw [lane, (lt_iff_lanes w_pos).mp hy i (by omega)]

/-- **The code of head and lane together** is below `2 ^ 35`, because they have no bit in common. -/
theorem code_lt {f c n x : ℕ} (h : Ready f n x) (hF : Fits c n x) (hc : c < 2 ^ 35) (i : ℕ) :
    key (lane x i) + c * 2 ^ PackedTest.E < 2 ^ (PackedTest.K - 1) := by
  rw [add_of_land (hF.head i)]
  refine Nat.or_lt_two_pow (h.small i) ?_
  calc c * 2 ^ PackedTest.E < 2 ^ 35 * 2 ^ PackedTest.E := Nat.mul_lt_mul_of_pos_right hc
           (by positivity)
    _ = 2 ^ (PackedTest.E + 35) := by rw [pow_add, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right two_pos code_room

/-! ### Factors -/

/-- The test of two factors. -/
theorem factors_lt {p r : ℕ} (h : Nat.beq (Nat.shiftRight (Nat.lor p r) 66) 0 = true) : p < 2 ^ 66 ∧
    r < 2 ^ 66 := by
  rw [Nat.beq_eq] at h
  change (p ||| r) >>> 66 = 0 at h
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at h
  have := h.resolve_left (by positivity)
  exact ⟨Nat.left_le_or.trans_lt this, Nat.right_le_or.trans_lt this⟩

/-- **The polynomial of a factor**: three digits. -/
noncomputable def fac (p : ℕ) : ℤ[X] :=
  C ((p % 2 ^ 31 : ℕ) : ℤ) + X * (C ((p / 2 ^ 31 % 2 ^ 31 : ℕ) : ℤ) + X * C ((p / 2 ^ 62 : ℕ) : ℤ))

theorem eval_fac (p : ℕ) : (fac p).eval (2 ^ PackedTest.bd) = p := by
  have h1 := Nat.div_add_mod p (2 ^ 31)
  have h2 := Nat.div_add_mod (p / 2 ^ 31) (2 ^ 31)
  rw [Nat.div_div_eq_div_mul, ← pow_add] at h2
  simp only [fac, eval_add, eval_mul, eval_C, eval_X, bd_eq]
  have h3 : ((p % 2 ^ 31 : ℕ) : ℤ) + 2 ^ 31 * (((p / 2 ^ 31 % 2 ^ 31 : ℕ) : ℤ) + 2 ^ 31 *
      ((p / 2 ^ 62 : ℕ) : ℤ)) =
      ((2 ^ 31 * (2 ^ 31 * (p / 2 ^ (31 + 31)) + p / 2 ^ 31 % 2 ^ 31) + p % 2 ^ 31 : ℕ) : ℤ) := by
        push_cast
        ring
  rw [h3, h2, h1]

theorem norm_eq (p : ℕ) : PackedTest.norm p = p % 2 ^ 31 + p / 2 ^ 31 % 2 ^ 31 + p / 2 ^ 62 := by
  change (p &&& PackedTest.low PackedTest.bd) +
      ((p >>> PackedTest.bd) &&& PackedTest.low PackedTest.bd) + p >>> 62 = _
  rw [low_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, bd_eq]

theorem deg_cases (p : ℕ) : (p < 2 ^ 31 ∧ PackedTest.deg p = 0) ∨ (2 ^ 31 ≤ p ∧ p < 2 ^ 62 ∧
    PackedTest.deg p = 1) ∨
    (2 ^ 62 ≤ p ∧ PackedTest.deg p = 2) := by
  have h : PackedTest.deg p = PackedTest.cif (Nat.beq (p >>> 31) 0) 0
      (PackedTest.cif (Nat.beq (p >>> 62) 0) 1 2) := by
    rw [← bd_eq]; rfl
  rw [h, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  cases h1 : Nat.beq (p / 2 ^ 31) 0 with
  | true =>
    rw [Nat.beq_eq] at h1
    exact Or.inl ⟨by omega, rfl⟩
  | false =>
    have h1 : p / 2 ^ 31 ≠ 0 := by rwa [Ne, ← Nat.beq_eq, Bool.not_eq_true]
    cases h2 : Nat.beq (p / 2 ^ 62) 0 with
    | true =>
      rw [Nat.beq_eq] at h2
      exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
    | false =>
      have h2 : p / 2 ^ 62 ≠ 0 := by rwa [Ne, ← Nat.beq_eq, Bool.not_eq_true]
      exact Or.inr (Or.inr ⟨by omega, rfl⟩)

theorem deg_mono {p q : ℕ} (h : p ≤ q) : PackedTest.deg p ≤ PackedTest.deg q := by
  rcases deg_cases p with ⟨a, b⟩ | ⟨a, a', b⟩ | ⟨a, b⟩ <;> rcases deg_cases q with ⟨c, d⟩ |
      ⟨c, c', d⟩ | ⟨c, d⟩ <;> omega

/-- The size of the product with a factor. -/
theorem bdd_fac {B d p e : ℕ} {g : ℤ[X]} (hg : Bdd B d g) (he : PackedTest.deg p ≤ e) : Bdd
    (PackedTest.norm p * B) (d + e) (fac p * g) := by
  have h : fac p * g = C ((p % 2 ^ 31 : ℕ) : ℤ) * g + X * (C ((p / 2 ^ 31 % 2 ^ 31 : ℕ) : ℤ) * g) +
      X * (X * (C ((p / 2 ^ 62 : ℕ) : ℤ) * g)) := by rw [fac]; ring
  have h0 := hg.C_mul ((p % 2 ^ 31 : ℕ) : ℤ)
  have h1 := (hg.C_mul ((p / 2 ^ 31 % 2 ^ 31 : ℕ) : ℤ)).X_mul
  have h2 := (hg.C_mul ((p / 2 ^ 62 : ℕ) : ℤ)).X_mul.X_mul
  simp only [Int.natAbs_natCast] at h0 h1 h2
  have h1' : Bdd (p / 2 ^ 31 % 2 ^ 31 * B) (d + e) (X * (C ((p / 2 ^ 31 % 2 ^ 31 : ℕ) : ℤ) * g)) :=
      by
    rcases deg_cases p with ⟨a, b⟩ | ⟨a, a', b⟩ | ⟨a, b⟩
    · rw [show p / 2 ^ 31 % 2 ^ 31 = 0 by omega]
      simp only [Nat.cast_zero, C_0, zero_mul, mul_zero]
      exact bdd_zero _ _
    · exact h1.mono le_rfl (by omega)
    · exact h1.mono le_rfl (by omega)
  have h2' : Bdd (p / 2 ^ 62 * B) (d + e) (X * (X * (C ((p / 2 ^ 62 : ℕ) : ℤ) * g))) := by
    rcases deg_cases p with ⟨a, b⟩ | ⟨a, a', b⟩ | ⟨a, b⟩
    · rw [show p / 2 ^ 62 = 0 by omega]
      simp only [Nat.cast_zero, C_0, zero_mul, mul_zero]
      exact bdd_zero _ _
    · rw [show p / 2 ^ 62 = 0 by omega]
      simp only [Nat.cast_zero, C_0, zero_mul, mul_zero]
      exact bdd_zero _ _
    · exact h2.mono le_rfl (by omega)
  rw [h, norm_eq, Nat.add_mul, Nat.add_mul]
  exact ((h0.mono le_rfl (Nat.le_add_right _ _)).add h1').add h2'

/-- The polynomial `p - r`. -/
noncomputable def dif (p r : ℕ) : ℤ[X] := fac p - fac r
theorem eval_dif (p r : ℕ) : (dif p r).eval (2 ^ PackedTest.bd) = (p : ℤ) - r := by
  rw [dif, eval_sub, eval_fac, eval_fac]
theorem dif_neg (p r : ℕ) : dif r p = -dif p r := by rw [dif, dif, neg_sub]
theorem bdd_dif {B d p r : ℕ} {g : ℤ[X]} (hg : Bdd B d g) :
    Bdd ((PackedTest.norm p + PackedTest.norm r) * B) (d + PackedTest.deg (p ||| r))
        (dif p r * g) := by
  rw [dif, sub_mul, Nat.add_mul]
  exact (bdd_fac hg (deg_mono Nat.left_le_or)).sub (bdd_fac hg (deg_mono Nat.right_le_or))

/-- The factor of a closed letter: the variable stands for `d - 4`, and `h ≤ 10`. -/
theorem bdd_own {B d h : ℕ} {g : ℤ[X]} (hg : Bdd B d g) (hh : h ≤ 10) :
    Bdd (B * 7) (d + 1) ((X + C (4 - (h : ℤ))) * g) := by
  have h1 := (hg.C_mul (4 - (h : ℤ))).mono (B' := 6 * B) (Nat.mul_le_mul_right _ (by omega))
      (Nat.le_succ d)
  rw [add_mul, show B * 7 = B + 6 * B by ring]
  exact hg.X_mul.add h1
/-- The two factors of `own`. -/
theorem eval_own (p r h : ℕ) : (dif p r * (X + C (4 - (h : ℤ)))).eval (2 ^ PackedTest.bd) =
    ((p * PackedTest.dm + r * h : ℕ) : ℤ) - ((r * PackedTest.dm + p * h : ℕ) : ℤ) := by
  have h1 : ((PackedTest.dm : ℕ) : ℤ) = 2 ^ PackedTest.bd + 4 := by rw [bd_eq]; decide
  rw [eval_mul, eval_dif, eval_add, eval_X, eval_C]
  push_cast
  rw [h1]
  ring

/-- **What the test of a term says.** -/
theorem room_spec {b R p r b0 D0 f : ℕ} (h : PackedTest.room b R p r b0 D0 f = true) :
    (PackedTest.norm p + PackedTest.norm r) * f * 2 ^ b0 ≤ cap b R ∧ D0 + PackedTest.deg (p ||| r) ≤
        6 := by
  obtain ⟨h1, h2⟩ := cif_true h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  change (R + 2) * (((PackedTest.norm p + PackedTest.norm r) * f) <<< b0) + 1 <<< b ≤
      PackedTest.low PackedTest.bd at h1
  change D0 + PackedTest.deg (p ||| r) ≤ 6 at h2
  rw [low_eq, bd_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul] at h1
  refine ⟨(Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_, by omega⟩
  rw [Nat.mul_comm]
  change (R + 2) * _ ≤ _
  omega

/-- **A block with a factor**: the contributions are small, and they have the right sum. -/
theorem Scaled.room {b R p r b0 D0 n x y : ℕ} (h : Scaled p r n x y)
    (hx : x < 2 ^ (PackedTest.w * n)) (hb : b < 30)
    (hd : Dig (2 ^ b0) D0 x) (h1 : PackedTest.room b R p r b0 D0 1 = true) :
    Dig (cap b R) 6 y ∧ ∀ a, arr a y = dif p r • arr a x := by
  obtain ⟨h2, h3⟩ := room_spec h1
  have hB (i : ℕ) : Bdd (cap b R) 6 (dif p r * PackedSound.pv (lane x i)) :=
    (bdd_dif (hd i)).mono (by rwa [Nat.mul_one] at h2) (by omega)
  exact ⟨h.dig (eval_dif p r) hB (cap_room hb).2, h.sum hx (eval_dif p r) hB (cap_room hb).2⟩
/-- The same for the test of a closed letter, when the letter is not in the blade. -/
theorem room_weak {b R p r b0 D0 : ℕ} (h : PackedTest.room b R p r b0 D0 7 = true) : PackedTest.room
    b R p r b0 D0 1 = true := by
  obtain ⟨h1, h2⟩ := cif_true h
  have h1 := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 : ((PackedTest.norm p + PackedTest.norm r) * 1) <<< b0 ≤
      ((PackedTest.norm p + PackedTest.norm r) * 7) <<< b0 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num))
  have h4 := Nat.mul_le_mul_left (R + 2) h3
  change (R + 2) * (((PackedTest.norm p + PackedTest.norm r) * 7) <<< b0) + 1 <<< b ≤
      PackedTest.low PackedTest.bd at h1
  change D0 + PackedTest.deg (p ||| r) ≤ 6 at h2
  have e1 : Nat.ble ((R + 2) * (((PackedTest.norm p + PackedTest.norm r) * 1) <<< b0) + 1 <<< b)
      (PackedTest.low PackedTest.bd) = true :=
    Nat.ble_eq_true_of_le (by omega)
  change PackedTest.cif (Nat.ble ((R + 2) * (((PackedTest.norm p + PackedTest.norm r) * 1) <<< b0) +
      1 <<< b) (PackedTest.low PackedTest.bd))
    (Nat.ble (D0 + PackedTest.deg (p ||| r)) 6) false = true
  rw [e1]
  exact Nat.ble_eq_true_of_le (by omega)
theorem deg_le (p : ℕ) : PackedTest.deg p ≤ 2 := by
  rcases deg_cases p with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
/-- What the test of the degree says. -/
theorem upto_spec {N D n x : ℕ} (hn : n ≤ N) (hx : x < 2 ^ (PackedTest.w * n)) (hD : D < 7)
    (h : PackedTest.upto N D n x = true) :
    Dig (2 ^ 29) D x := by
  intro i
  by_cases hi : i < n
  · obtain ⟨f, h1, h2⟩ := small_block (b := 29) (by norm_num) hD (Nat.beq_eq.mp h) i ⟨hi, by omega⟩
    have h3 : pv (lane x i) = f := by
      refine h1.dec_eq bd_pos (h2.mono le_rfl (show D ≤ 6 by omega)) ?_
      rw [bd_eq]
      exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    rw [h3]; exact h2
  · rw [lane, (lt_iff_lanes w_pos).mp hx i (by omega), pv_zero]
    exact bdd_zero _ _
/-- **The factor of a closed letter in the blade**: `(p - r) * (d - h)`. -/
theorem Scaled.own {b R p r b0 D0 n x y h : ℕ} (hs : Scaled (p * PackedTest.dm + r * h)
    (r * PackedTest.dm + p * h) n x y)
    (hx : x < 2 ^ (PackedTest.w * n)) (hb : b < 30) (hh : h ≤ 10) (hd : Dig (2 ^ b0) D0 x)
    (h1 : PackedTest.room b R p r b0 D0 7 = true) (hd' : Dig (2 ^ 29) (5 - PackedTest.deg (p ||| r))
        x) :
    Dig (cap b R) 6 y ∧ ∀ a, arr a y = (dif p r * (X + C (4 - (h : ℤ)))) • arr a x := by
  obtain ⟨h2, h3⟩ := room_spec h1
  have hB (i : ℕ) : Bdd (cap b R) 6 (dif p r * (X + C (4 - (h : ℤ))) * PackedSound.pv (lane x i)) :=
      by
    rw [mul_assoc]
    have hg : Bdd (2 ^ b0) (5 - PackedTest.deg (p ||| r)) (PackedSound.pv (lane x i)) :=
        ⟨(hd' i).deg, (hd i).le⟩
    have := deg_le (p ||| r)
    refine (bdd_dif (bdd_own hg hh)).mono ?_ (by omega)
    calc _ = (PackedTest.norm p + PackedTest.norm r) * 7 * 2 ^ b0 := by ring
      _ ≤ _ := h2
  exact ⟨hs.dig (eval_own p r h) hB (cap_room hb).2, hs.sum hx (eval_own p r h) hB (cap_room hb).2⟩

end QED.FourLoop.LineTrace.PackedSound
