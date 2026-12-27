/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFourA.Num.EvalTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithm and the arctangent

`logShifted T x` is the logarithm of the number that `x` stands for, plus `512 * log 2`, so that the
result is not negative. `arctanQuot T n d` is the arctangent of `n / d`. In both cases the argument
is split into a table argument and one quotient of natural numbers which is at most `1 / 256`. The
quotient is exact before it is rounded once.
-/

@[expose] public section

namespace QED.FourLoop.SetFourA.Num.Eval

noncomputable section

variable {T : Table}

/-! ### Dropping the additional places of a table entry -/

theorem fine_shift {P n : ℕ} {v ε : ℝ} (h : |(n : ℝ) - 2 ^ (P + 24) * v| ≤ ε)
    (hε : ε ≤ 2 ^ 24 * (1 / 4)) : -(5 / 4) ≤ (Nat.shiftRight n 24 : ℕ) - 2 ^ P * v ∧
      (Nat.shiftRight n 24 : ℕ) - 2 ^ P * v ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := shift_bounds n 24
  have e : (2 : ℝ) ^ (P + 24) * v / 2 ^ 24 = 2 ^ P * v := by
    rw [pow_add]
    field_simp
  obtain ⟨h3, h4⟩ := abs_le.mp h
  have h5 := div_le_div_of_nonneg_right h3 (two_pos 24).le
  have h6 := div_le_div_of_nonneg_right h4 (two_pos 24).le
  rw [sub_div, e] at h5 h6
  rw [neg_div] at h5
  have h7 : ε / 2 ^ 24 ≤ 1 / 4 := by
    rw [div_le_iff₀ (two_pos 24)]
    linarith
  constructor <;> linarith

/-! ### The logarithm -/

/-- The logarithm for the binary exponent `e` of `x`. -/
def logFrom (T : Table) (x e : ℕ) : ℕ :=
  letI k := Nat.shiftRight (Nat.shiftLeft x 8) e
  Nat.add
    (Nat.shiftRight (Nat.add (Nat.mul (Nat.sub (Nat.add e 512) T.bits) T.logTwo)
      (lane T.width T.logs (Nat.sub k 256))) 24)
    (Nat.mul 2 (smallQuotient false T.bits T.terms
      (Nat.sub (Nat.shiftLeft x 8) (Nat.shiftLeft k e))
      (Nat.add (Nat.shiftLeft x 8) (Nat.shiftLeft k e))))

/-- `512 * log 2` plus the logarithm of `x / 2 ^ T.bits`. -/
def logShifted (T : Table) (x : ℕ) : ℕ := logFrom T x (binaryExponent x)

/-- The same with a proposal for the binary exponent. A wrong proposal costs time only. -/
def logWith (T : Table) (k x : ℕ) : ℕ := logFrom T x (exponentWith k x)

theorem logWith_eq (T : Table) (k x : ℕ) : logWith T k x = logShifted T x := by
  unfold logWith logShifted
  rw [exponentWith_eq]

/-- **The logarithm, with an error of at most ten units.** -/
theorem logShifted_error (hT : T.Valid) {x : ℕ} (hx : x ≠ 0)
    (h1 : T.bits ≤ binaryExponent x + 512) (h2 : binaryExponent x ≤ T.bits + 512) :
    |(logShifted T x : ℝ) - 2 ^ T.bits * (512 * Real.log 2 + Real.log (scaled T.bits x))| ≤ 10 := by
  obtain ⟨hlo, hhi⟩ := binaryExponent_bounds hx
  set e := binaryExponent x with he
  set P := T.bits with hP
  -- the table index
  obtain ⟨k, hk⟩ : ∃ k, k = x * 256 / 2 ^ e := ⟨_, rfl⟩
  have hk1 : k * 2 ^ e ≤ x * 256 := hk ▸ Nat.div_mul_le_self _ _
  have hk2 : x * 256 < 2 ^ e * (k + 1) := hk ▸ Nat.lt_mul_div_succ _ (Nat.two_pow_pos e)
  have hk3 : 256 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (Nat.two_pow_pos e), Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hlo
  have hk4 : k < 512 := by
    rw [hk, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)]
    rw [pow_succ] at hhi
    omega
  obtain ⟨i, rfl⟩ : ∃ i, k = 256 + i := ⟨k - 256, by omega⟩
  have hi : i ≤ 256 := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = e + 512 - P := ⟨_, rfl⟩
  have hm1 : m ≤ 1024 := by omega
  have hm2 : (m : ℝ) = e + 512 - P := by
    rw [hm, Nat.cast_sub h1]
    push_cast
    ring
  -- the small quotient
  obtain ⟨p, hp⟩ : ∃ p, p = x * 256 - (256 + i) * 2 ^ e := ⟨_, rfl⟩
  have hp1 : p + (256 + i) * 2 ^ e = x * 256 := by omega
  have hp2 : p < 2 ^ e := by
    have : 2 ^ e * (256 + i + 1) = (256 + i) * 2 ^ e + 2 ^ e := by ring
    omega
  obtain ⟨q, hq⟩ : ∃ q, q = x * 256 + (256 + i) * 2 ^ e := ⟨_, rfl⟩
  have hpq : 256 * p ≤ q := by
    have : 256 * 2 ^ e ≤ (256 + i) * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
    omega
  have hq0 : 0 < q := by
    have := Nat.two_pow_pos e
    omega
  have hs := smallQuotient_error false hq0 hpq (termCount_le P)
  rw [← hT.terms] at hs
  -- the result in these numbers
  have hr : logShifted T x = Nat.shiftRight (m * T.logTwo + lane T.width T.logs i) 24
      + 2 * smallQuotient false P T.terms p q := by
    have k1 : Nat.shiftRight (Nat.shiftLeft x 8) e = 256 + i := by
      rw [left_eq, shift_eq]
      exact hk.symm
    unfold logShifted logFrom
    rw [← he, k1, left_eq, left_eq]
    change Nat.shiftRight ((e + 512 - P) * T.logTwo + lane T.width T.logs (256 + i - 256)) 24
      + 2 * smallQuotient false P T.terms (x * 256 - (256 + i) * 2 ^ e)
        (x * 256 + (256 + i) * 2 ^ e) = _
    rw [← hm, ← hp, ← hq, Nat.add_sub_cancel_left]
  -- the logarithm in these numbers
  have hx0 : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hE : (0 : ℝ) < 2 ^ e := two_pos e
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hp1' : (p : ℝ) + (256 + i) * 2 ^ e = x * 256 := by exact_mod_cast hp1
  have hq' : (q : ℝ) = x * 256 + (256 + i) * 2 ^ e := by
    rw [hq]
    push_cast
    ring
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hz : (p : ℝ) / q ≤ 1 / 2 := by
    rw [div_le_iff₀ hq0']
    have : (256 : ℝ) * p ≤ q := by exact_mod_cast hpq
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hv := smallValue_false (by positivity) hz
  have hquot : (1 + (p : ℝ) / q) / (1 - p / q) = x * 256 / ((256 + i) * 2 ^ e) := by
    have h3 : (1 : ℝ) - p / q ≠ 0 := by linarith
    have h4 : (0 : ℝ) < (256 + i) * 2 ^ e := by positivity
    have h5 : (p : ℝ) / q * q = p := div_mul_cancel₀ _ hq0'.ne'
    rw [div_eq_div_iff h3 h4.ne']
    refine mul_right_cancel₀ hq0'.ne' ?_
    have h6 : (1 + (p : ℝ) / q) * ((256 + i) * 2 ^ e) * q
        = (q + p / q * q) * ((256 + i) * 2 ^ e) := by ring
    have h7 : (x : ℝ) * 256 * (1 - p / q) * q = x * 256 * (q - p / q * q) := by ring
    rw [h6, h7, h5, hq', ← hp1']
    ring
  have hlog : 512 * Real.log 2 + Real.log (scaled P x)
      = m * Real.log 2 + Real.log ((256 + i) / 256) + 2 * smallValue false (p / q) := by
    rw [hv, hquot, scaled, Real.log_div hx0.ne' (two_pos P).ne',
      
      Real.log_div (by positivity : (256 + (i : ℝ)) ≠ 0) (by norm_num),
      Real.log_div (by positivity : (x : ℝ) * 256 ≠ 0) (by positivity),
      Real.log_mul hx0.ne' (by norm_num),
      Real.log_mul (by positivity : (256 + (i : ℝ)) ≠ 0) hE.ne',
      Real.log_pow, Real.log_pow, hm2]
    ring
  -- the errors
  have hmain : |((m * T.logTwo + lane T.width T.logs i : ℕ) : ℝ)
      - 2 ^ (P + 24) * (m * Real.log 2 + Real.log ((256 + i) / 256))| ≤ 1025 * 2048 := by
    have a1 := hT.logTwo
    have a2 := hT.logs i hi
    have a3 : (m : ℝ) ≤ 1024 := by exact_mod_cast hm1
    have a4 : |(m : ℝ) * (T.logTwo - 2 ^ (P + 24) * Real.log 2)| ≤ 1024 * 2048 := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul a3 a1 (abs_nonneg _) (by norm_num)
    push_cast
    rw [abs_le] at a2 a4 ⊢
    constructor <;> linarith [a2.1, a2.2, a4.1, a4.2]
  obtain ⟨b1, b2⟩ := fine_shift hmain (by norm_num)
  obtain ⟨b3, b4⟩ := abs_le.mp hs
  rw [hr, hlog]
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-! ### The arctangent -/

/-- The arctangent of `n / d` for `n ≤ d`; `up = false` subtracts it from half of `π`. -/
def arctanPart (T : Table) (up : Bool) (n d : ℕ) : ℕ :=
  letI k := Nat.div (Nat.shiftLeft n 8) d
  letI s := smallQuotient true T.bits T.terms (Nat.sub (Nat.shiftLeft n 8) (Nat.mul k d))
    (Nat.add (Nat.shiftLeft d 8) (Nat.mul k n))
  @Bool.rec (fun _ => ℕ)
    (Nat.sub (Nat.shiftRight (Nat.sub T.halfPi (lane T.width T.angles k)) 24) s)
    (Nat.add (Nat.shiftRight (lane T.width T.angles k) 24) s) up

/-- The arctangent of `n / d`. -/
def arctanQuot (T : Table) (n d : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) (arctanPart T false d n) (arctanPart T true n d) (Nat.ble n d)

/-- The arctangent for `n ≤ d` as a table value and a small quotient. -/
theorem arctan_split {n d k p q : ℕ} (hd : 0 < d) (hp : p + k * d = n * 256)
    (hq : q = d * 256 + k * n) :
    Real.arctan ((n : ℝ) / d) = Real.arctan ((k : ℝ) / 256) + smallValue true (p / q) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp' : (p : ℝ) = n * 256 - k * d := by
    have : (p : ℝ) + k * d = n * 256 := by exact_mod_cast hp
    linarith
  have hq' : (q : ℝ) = d * 256 + k * n := by
    rw [hq]
    push_cast
    ring
  have h : Real.arctan ((n : ℝ) / d) + Real.arctan (-((k : ℝ) / 256)) = Real.arctan (p / q) := by
    have h0 : (0 : ℝ) ≤ n / d * (k / 256) := by positivity
    rw [Real.arctan_add (by linarith)]
    congr 1
    rw [hp', hq']
    have h1 : (1 : ℝ) - n / d * -(k / 256) = (d * 256 + k * n) / (d * 256) := by
      field_simp
      ring
    have h2 : (n : ℝ) / d + -(k / 256) = (n * 256 - k * d) / (d * 256) := by
      field_simp
      ring
    rw [h1, h2, div_div_div_cancel_right₀ (by positivity)]
  rw [Real.arctan_neg] at h
  rw [smallValue_true]
  linarith

theorem arctanPart_error (hT : T.Valid) (up : Bool) {n d : ℕ} (hd : 0 < d) (hnd : n ≤ d) :
    |(arctanPart T up n d : ℝ) - 2 ^ T.bits *
      (bif up then Real.arctan (n / d) else Real.pi / 2 - Real.arctan (n / d))| ≤ 6 := by
  set P := T.bits with hP
  obtain ⟨k, hk⟩ : ∃ k, k = n * 256 / d := ⟨_, rfl⟩
  have hk1 : k * d ≤ n * 256 := hk ▸ Nat.div_mul_le_self _ _
  have hk2 : n * 256 < d * (k + 1) := hk ▸ Nat.lt_mul_div_succ _ hd
  have hk3 : k ≤ 256 := by
    rw [hk]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hnd)
  obtain ⟨p, hp⟩ : ∃ p, p = n * 256 - k * d := ⟨_, rfl⟩
  have hp1 : p + k * d = n * 256 := by omega
  have hp2 : p < d := by
    have : d * (k + 1) = k * d + d := by ring
    omega
  obtain ⟨q, hq⟩ : ∃ q, q = d * 256 + k * n := ⟨_, rfl⟩
  have hs := smallQuotient_error true (p := p) (q := q) (by omega) (by omega) (termCount_le P)
  rw [← hT.terms] at hs
  have hr : arctanPart T up n d = bif up then
      Nat.shiftRight (lane T.width T.angles k) 24 + smallQuotient true P T.terms p q
      else Nat.shiftRight (T.halfPi - lane T.width T.angles k) 24
        - smallQuotient true P T.terms p q := by
    unfold arctanPart
    rw [left_eq, left_eq]
    have pick : ∀ a b : ℕ, @Bool.rec (fun _ => ℕ) b a up = bif up then a else b := by
      cases up <;> exact fun _ _ => rfl
    rw [pick]
    change (bif up then Nat.shiftRight (lane T.width T.angles (n * 256 / d)) 24
        + smallQuotient true P T.terms (n * 256 - n * 256 / d * d) (d * 256 + n * 256 / d * n)
      else Nat.shiftRight (T.halfPi - lane T.width T.angles (n * 256 / d)) 24
        - smallQuotient true P T.terms (n * 256 - n * 256 / d * d)
          (d * 256 + n * 256 / d * n)) = _
    rw [← hk, ← hp, ← hq]
  have hsplit := arctan_split hd hp1 hq
  have hl := hT.angles k hk3
  obtain ⟨b3, b4⟩ := abs_le.mp hs
  rw [hr]
  cases up
  · have hh := hT.halfPi
    -- the difference of the fine numbers
    have hdiff : |((T.halfPi - lane T.width T.angles k : ℕ) : ℝ)
        - 2 ^ (P + 24) * (Real.pi / 2 - Real.arctan (k / 256))| ≤ 6144 := by
      have hge : 0 ≤ 2 ^ (P + 24) * (Real.pi / 2 - Real.arctan (k / 256)) :=
        mul_nonneg (two_pos _).le (by linarith [Real.arctan_lt_pi_div_two ((k : ℝ) / 256)])
      rw [abs_le] at hl hh
      rcases le_total (lane T.width T.angles k) T.halfPi with hc | hc
      · rw [Nat.cast_sub hc, abs_le]
        constructor <;> linarith [hl.1, hl.2, hh.1, hh.2]
      · rw [Nat.sub_eq_zero_of_le hc]
        have hc' : (T.halfPi : ℝ) ≤ lane T.width T.angles k := by exact_mod_cast hc
        rw [abs_le]
        push_cast
        constructor <;> linarith [hl.1, hl.2, hh.1, hh.2]
    obtain ⟨b1, b2⟩ := fine_shift hdiff (by norm_num)
    rw [Bool.cond_false, Bool.cond_false, hsplit]
    have hge : 0 ≤ 2 ^ P * (Real.pi / 2 - Real.arctan ((n : ℝ) / d)) :=
      mul_nonneg (two_pos _).le (by linarith [Real.arctan_lt_pi_div_two ((n : ℝ) / d)])
    rw [hsplit] at hge
    set u : ℕ := Nat.shiftRight (T.halfPi - lane T.width T.angles k) 24
    set s : ℕ := smallQuotient true P T.terms p q
    rcases le_total s u with hc | hc
    · rw [Nat.cast_sub hc, abs_le]
      constructor <;> linarith
    · rw [Nat.sub_eq_zero_of_le hc]
      have hc' : (u : ℝ) ≤ s := by exact_mod_cast hc
      rw [abs_le]
      push_cast
      constructor <;> linarith
  · obtain ⟨b1, b2⟩ := fine_shift hl (by norm_num)
    rw [Bool.cond_true, Bool.cond_true, hsplit]
    push_cast
    rw [abs_le]
    constructor <;> linarith

/-- **The arctangent of a quotient, with an error of at most six units.** -/
theorem arctanQuot_error (hT : T.Valid) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |(arctanQuot T n d : ℝ) - 2 ^ T.bits * Real.arctan (n / d)| ≤ 6 := by
  unfold arctanQuot
  cases h : Nat.ble n d
  · have hdn : d < n := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (not_lt.mp hc)] at h
      exact Bool.noConfusion h
    have h1 := arctanPart_error hT false (hd.trans hdn) hdn.le
    have hn' : (0 : ℝ) < n := by exact_mod_cast hd.trans hdn
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h2 := Real.arctan_inv_of_pos (div_pos hn' hd')
    rw [inv_div] at h2
    rw [Bool.cond_false] at h1
    rw [h2, sub_sub_cancel] at h1
    exact h1
  · exact arctanPart_error hT true hd (Nat.le_of_ble_eq_true h)

/-- The series `arctan x / x` for `x ^ 2` given, with at least `(P + 4) / 4` coefficients. -/
def arctanSeries (_P : ℕ) (terms : Series) (y : ℕ) : ℕ := terms.minus y

/-- **The quotient `arctan x / x` from `x ^ 2 ≤ 1 / 16`, with an error of at most four units.** -/
theorem arctanSeries_error {P k y : ℕ} (hk : P + 1 ≤ 4 * k) (hy : 16 * y ≤ 2 ^ P) {x : ℝ}
    (hx : x ≠ 0) (hxy : x ^ 2 = scaled P y) :
    |(arctanSeries P (oddSeriesOf P k) y : ℝ) - 2 ^ P * (Real.arctan x / x)| ≤ 4 := by
  have hD := two_pos P
  have hy' : (16 : ℝ) * y ≤ 2 ^ P := by exact_mod_cast hy
  have hW : (y : ℝ) = 2 ^ P * x ^ 2 := by
    rw [hxy, scaled]
    field_simp
  have hw : -(1 / 2) ≤ x ^ 2 := by linarith [sq_nonneg x]
  have h := oddSeriesOf_error true (P := P) (W := y) (k := k) (x := x ^ 2) (δ := 0) (ρ := 1 / 16)
    (K := 3) (by omega) (by simpa [signOf] using hw) (by rw [hW, sub_self, abs_zero]) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [signOf, Bool.cond_true, one_mul] at h
  have hcut : (1 / 16 : ℝ) ^ k * (2 ^ P * 2) ≤ 1 := by
    rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one,
      ← pow_succ, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hk
  have e : Real.arctan x / x = atanTail (x ^ 2) 0 := by
    rw [← atanTail_arctan x]
    field_simp
  rw [e]
  exact h.trans (by linarith)

end

end QED.FourLoop.SetFourA.Num.Eval
end
