/-
Released under Apache 2.0.
-/
module
public import QED.FourLoop.SetOneC.NumOuterLip
public import QED.FourLoop.SetOneC.NumBoundOuter
public import QED.FourLoop.SetOneC.NumRelBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Group I(c), decimals: bounds of the derivatives of the inner functions

The derivatives of the inner functions in `K`, given by `InnerDerivs` off the diagonal, are bounded
uniformly for `K` in a compact subset of `(0, ∞)` and all `L > 0` with `L ≠ K`; the bounds decay
for large `L`. The formulas of `derE`, `derN` and `derQ` have a pole at `L = K` in the single
coefficients. Their bounds come from the Lipschitz bounds of the functions. For large `L`
the derivative of `Q L² - J(K) / 2` is bounded through the formula (`slope_X`).

With `h = (1 + L) ^ (-3 / 4)` the bounds are multiples of `h²` for `E`, `h L / (L + 4)` for `N`,
`h L` for `F`, `1 / (L + 4)²` for `Q`, and `h` for `A` and `Q L² - J(K) / 2`.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.FourLoop.DressedLoop.Num.Outer

open QED.FourLoop.DressedLoop.Num.Bound

noncomputable section

variable {K L k κ : ℝ}

/-! ### The functions `E`, `N`, `F`, `Q` -/

theorem slope_E (hκ : 0 ≤ κ) : ∃ C, 0 ≤ C ∧ ∀ K L, 0 < K → K ≤ κ → 0 < L → InnerDerivs K L →
    |derE K L (funE K L) (funN K L) (funF K L)| ≤ C * (half L * half L) := by
  have ha := ratio_pos (by linarith : 0 ≤ κ + 1)
  refine ⟨ratio (κ + 1) ^ 2 / 2 * 30, by positivity, fun K L hK h hL H => ?_⟩
  have hj := loopJ_pos hL
  have hh := half_pos' hL
  refine (slope_le (κ := κ + 1) hK (by linarith) (by positivity) H.KE fun x h0 h1 =>
    funE_lip h0 hK.le h1 (by linarith) hL).trans ?_
  calc ratio (κ + 1) ^ 2 / 2 * (loopJ L / (4 + L))
      = ratio (κ + 1) ^ 2 / 2 * (loopJ L * (1 / (L + 4))) := by rw [add_comm 4 L]; ring
    _ ≤ ratio (κ + 1) ^ 2 / 2 * (30 * half L * half L) := by
        have := loopJ_le_half hL
        have := inv_le_half hL
        gcongr
    _ = _ := by ring

theorem slope_N (hκ : 0 ≤ κ) : ∃ C, 0 ≤ C ∧ ∀ K L, 0 < K → K ≤ κ → 0 < L → InnerDerivs K L →
    |derN K L (funE K L) (funN K L) (funF K L)| ≤ C * half L * (L / (L + 4)) := by
  have ha := cN_nonneg (by linarith : 0 ≤ κ + 1)
  refine ⟨2 * cN (κ + 1) * 30, by positivity, fun K L hK h hL H => ?_⟩
  have hj := loopJ_pos hL
  refine (slope_le (κ := κ + 1) hK (by linarith) (by positivity) H.KN fun x h0 h1 =>
    funN_lip h0 hK.le h1 (by linarith) hL).trans ?_
  calc 2 * cN (κ + 1) * (L / (4 + L)) * loopJ L
      ≤ 2 * cN (κ + 1) * (L / (4 + L)) * (30 * half L) := by
        have := loopJ_le_half hL
        gcongr
    _ = _ := by rw [add_comm 4 L]; ring

theorem slope_F (hκ : 0 ≤ κ) : ∃ C, 0 ≤ C ∧ ∀ K L, 0 < K → K ≤ κ → 0 < L →
    |derF K L (funE K L) (funN K L)| ≤ C * half L * L := by
  have ha := ratio_pos hκ
  refine ⟨30 * ratio κ + 60 * ratio κ * κ, by positivity, fun K L hK h hL => ?_⟩
  have hh := half_pos' hL
  obtain ⟨e0, e1⟩ := E_half hK.le h hL
  obtain ⟨n0, n1⟩ := N_half' hK.le h hL
  have n2 : funN K L ≤ 60 * ratio κ * κ * half L * L := by
    refine n1.trans ?_
    gcongr
    exact div_le_self hL.le (by linarith)
  have e2 : 2 * L * funE K L ≤ 2 * L * (15 * ratio κ * half L) := by gcongr
  have p1 : 0 ≤ 2 * L * funE K L := by positivity
  have p2 : 0 ≤ ratio κ * half L * L := by positivity
  have p3 : 0 ≤ ratio κ * κ * half L * L := by positivity
  rw [derF, abs_le]
  constructor <;> nlinarith

theorem slope_Q (hκ : 0 ≤ κ) : ∃ C, 0 ≤ C ∧ ∀ K L, 0 < K → K ≤ κ → 0 < L → InnerDerivs K L →
    |derQ K L (funE K L) (funN K L) (funF K L) (funQ K L)| ≤ C / (L + 4) ^ 2 := by
  have ha := cQ_nonneg (by linarith : 0 ≤ κ + 1)
  refine ⟨cQ (κ + 1), ha, fun K L hK h hL H => ?_⟩
  rw [add_comm L 4]
  exact slope_le (κ := κ + 1) hK (by linarith) (by positivity) H.KQ fun x h0 h1 =>
    funQ_lip h0 hK.le h1 (by linarith) hL

theorem slope_J (hk : 0 < k) (h : k ≤ K) (h' : K ≤ κ) :
    |derJ K (loopJ K)| ≤ (κ + 4) / (4 * k) := by
  have hK := hk.trans_le h
  have h0 := loopJ_pos hK
  have h1 := loopJ_le_one hK
  have e : derJ K (loopJ K) = (2 - (K + 2) * loopJ K) / (K * (K + 4)) := by
    unfold derJ
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < K * (K + 4))]
  have h2 : |2 - (K + 2) * loopJ K| ≤ κ + 4 := by
    have := mul_le_of_le_one_right (by linarith : 0 ≤ K + 2) h1
    have := mul_pos (by linarith : 0 < K + 2) h0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : 4 * k ≤ K * (K + 4) := by nlinarith
  have := hK.le.trans h'
  gcongr

/-! ### The function `Q L² - J(K) / 2` for large `L` -/

theorem frac_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : Y ≤ |y|) (hY : 0 < Y) : |x / y| ≤ X / Y := by
  rw [abs_div]
  have := (abs_nonneg _).trans hx
  gcongr

theorem sub_abs {p n B : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n) (h : p ≤ B) (h' : n ≤ B) :
    |p - n| ≤ B := abs_le.2 ⟨by linarith, by linarith⟩

/-- The common denominator of the coefficients of `derQ`. -/
def den (K L : ℝ) : ℝ := K * (K + 4) * ((K - L) * lam K L)

theorem den_ge (hk : 0 < k) (h : k ≤ K) (h' : K ≤ κ) (hL : 2 * κ + 1 ≤ L) :
    k * L ^ 3 / 2 ≤ |den K L| := by
  have hK := hk.trans_le h
  have hL0 : 0 < L := by linarith
  have h1 : L / 2 ≤ |K - L| := by rw [abs_sub_comm, le_abs]; left; linarith
  have h2 : L ^ 2 / 4 ≤ lam K L := by
    unfold lam
    nlinarith
  have h3 : 4 * k ≤ K * (K + 4) := by nlinarith
  rw [den, abs_mul, abs_mul (K - L), abs_of_pos (by positivity : 0 < K * (K + 4)),
    abs_of_pos (lam_pos hK hL0)]
  calc k * L ^ 3 / 2 = 4 * k * (L / 2 * (L ^ 2 / 4)) := by ring
    _ ≤ _ := by gcongr

/-- The derivative of `Q L² - J(K) / 2` without its cancelling leading terms. -/
theorem slope_X_eq (hK : 0 < K) (hL : 0 < L) (hKL : K ≠ L) (e n f q j : ℝ) :
    derQ K L e n f q * L ^ 2 - derJ K j / 2 =
      (L ^ 2 * (2 * K + 12) + L * (3 * K ^ 2 + 16) - K * (K + 4) ^ 2) / den K L +
      (K + 3 * L + 4) / (K + L + 4) *
        (-(2 * L ^ 2 * (2 * K ^ 2 + 5 * K + L + 4)) / den K L) * e +
      L ^ 2 * ((K ^ 3 + 8 * K ^ 2 * L + 4 * K ^ 2 + 10 * K * L + 2 * L ^ 2 + 8 * L) - K * L ^ 2) /
        (2 * K * L * den K L) * n +
      L ^ 2 * ((K ^ 2 + 8 * K * L + 8 * K + 16 * L + 16) - L ^ 2) /
        (2 * L * (K + L + 4) * den K L) * f -
      (K + 2) / (K * (K + 4)) * (q * L ^ 2 - j / 2) - q * (L ^ 2 / (K + L + 4)) := by
  have h1 : L ^ 2 * (2 * K + 12) + L * (3 * K ^ 2 + 16) - K * (K + 4) ^ 2 =
      L ^ 2 * (5 * K - L + 4) - (K - L) * lam K L := by unfold lam; ring
  have h2 := lam_pos hK hL
  have h3 := sub_ne_zero.2 hKL
  have h4 : K + L + 4 ≠ 0 := by positivity
  rw [h1]
  unfold derQ derJ den
  field_simp
  ring

/-- For large `L` the derivative of `Q L² - J(K) / 2` is small. -/
theorem slope_X_large (hk : 0 < k) (hκ : k ≤ κ) : ∃ C, 0 ≤ C ∧ ∀ K L, k ≤ K → K ≤ κ →
    2 * κ + 1 ≤ L → |derQ K L (funE K L) (funN K L) (funF K L) (funQ K L) * L ^ 2 -
      derJ K (loopJ K) / 2| ≤ C * half L := by
  have hκ0 := hk.trans_le hκ
  have ha := ratio_pos hκ0.le
  have ht := tailConst_pos hκ0.le
  set B1 := 2 * κ + 12 + (3 * κ ^ 2 + 16) + κ * (κ + 4) ^ 2 with hB1
  set B2 := 2 * κ ^ 2 + 5 * κ + 1 + 4 with hB2
  set B3 := κ ^ 3 + 8 * κ ^ 2 + 4 * κ ^ 2 + 10 * κ + 2 + 8 + κ with hB3
  set B4 := κ ^ 2 + 8 * κ + 8 * κ + 16 + 16 + 1 with hB4
  have b1 : 0 < B1 := by positivity
  have b2 : 0 < B2 := by positivity
  have b3 : 0 < B3 := by positivity
  have b4 : 0 < B4 := by positivity
  refine ⟨2 * B1 / k * 5 + 3 * (4 * B2 / k) * (15 * ratio κ) +
    B3 / k ^ 2 * (60 * ratio κ * κ) + B4 / k * (60 * κ) + (κ + 2) / (4 * k) * (tailConst κ * 30) +
    5 / 2 * ratio κ ^ 3, by positivity, fun K L h h' hL => ?_⟩
  have hK := hk.trans_le h
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hKL : K ≠ L := by
    intro e
    linarith
  have hd := den_ge hk h h' hL
  have hd0 : 0 < k * L ^ 3 / 2 := by positivity
  have hh := half_pos' hL0
  have l1 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have l2 : L ≤ L ^ 2 := le_self_pow₀ hL1 two_ne_zero
  obtain ⟨e0, e1⟩ := E_half hK.le h' hL0
  obtain ⟨n0, n1⟩ := N_half hK.le h' hL0
  obtain ⟨f0, f1⟩ := F_half hK.le hL0
  obtain ⟨q0, q1⟩ := Q_half hK.le h' hL0
  have hi : 1 / L ≤ 5 * half L := by
    have : 1 / L ≤ 5 * (1 / (L + 4)) := by
      rw [mul_one_div, div_le_div_iff₀ hL0 (by linarith)]
      linarith
    linarith [inv_le_half hL0]
  -- the constant term
  have t1 : |(L ^ 2 * (2 * K + 12) + L * (3 * K ^ 2 + 16) - K * (K + 4) ^ 2) / den K L| ≤
      2 * B1 / k * 5 * half L := by
    have p : |L ^ 2 * (2 * K + 12) + L * (3 * K ^ 2 + 16) - K * (K + 4) ^ 2| ≤ B1 * L ^ 2 := by
      have x1 : L ^ 2 * (2 * K + 12) ≤ L ^ 2 * (2 * κ + 12) := by gcongr
      have x2 : L * (3 * K ^ 2 + 16) ≤ L ^ 2 * (3 * κ ^ 2 + 16) := by gcongr
      have x3 : 1 * (K * (K + 4) ^ 2) ≤ L ^ 2 * (κ * (κ + 4) ^ 2) := by gcongr
      have y1 : 0 ≤ L ^ 2 * (2 * K + 12) := by positivity
      have y2 : 0 ≤ L * (3 * K ^ 2 + 16) := by positivity
      have y3 : 0 ≤ K * (K + 4) ^ 2 := by positivity
      refine sub_abs (by positivity) y3 ?_ ?_
      · rw [hB1]; linarith
      · rw [hB1]; linarith
    calc _ ≤ B1 * L ^ 2 / (k * L ^ 3 / 2) := frac_le p hd hd0
      _ = 2 * B1 / k * (1 / L) := by field_simp
      _ ≤ 2 * B1 / k * (5 * half L) := by gcongr
      _ = _ := by ring
  -- the term with `E`
  have t2 : |(K + 3 * L + 4) / (K + L + 4) *
      (-(2 * L ^ 2 * (2 * K ^ 2 + 5 * K + L + 4)) / den K L) * funE K L| ≤
      3 * (4 * B2 / k) * (15 * ratio κ) * half L := by
    have p : |-(2 * L ^ 2 * (2 * K ^ 2 + 5 * K + L + 4))| ≤ 2 * L ^ 2 * (B2 * L) := by
      rw [abs_neg, abs_of_pos (by positivity)]
      have : 2 * K ^ 2 * 1 + 5 * K * 1 + 1 * L + 4 * 1 ≤
          2 * κ ^ 2 * L + 5 * κ * L + 1 * L + 4 * L := by gcongr
      gcongr
      rw [hB2]
      linarith
    have p1 : |(K + 3 * L + 4) / (K + L + 4)| ≤ 3 := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      linarith
    have p2 : |-(2 * L ^ 2 * (2 * K ^ 2 + 5 * K + L + 4)) / den K L| ≤ 4 * B2 / k :=
      (frac_le p hd hd0).trans_eq (by field_simp; norm_num)
    rw [abs_mul, abs_mul, abs_of_nonneg e0]
    calc _ ≤ 3 * (4 * B2 / k) * (15 * ratio κ * half L) := by gcongr
      _ = _ := by ring
  -- the term with `N`
  have t3 : |L ^ 2 * ((K ^ 3 + 8 * K ^ 2 * L + 4 * K ^ 2 + 10 * K * L + 2 * L ^ 2 + 8 * L) -
      K * L ^ 2) / (2 * K * L * den K L) * funN K L| ≤
      B3 / k ^ 2 * (60 * ratio κ * κ) * half L := by
    have p : |(K ^ 3 + 8 * K ^ 2 * L + 4 * K ^ 2 + 10 * K * L + 2 * L ^ 2 + 8 * L) -
        K * L ^ 2| ≤ B3 * L ^ 2 := by
      have x : K ^ 3 * 1 + 8 * K ^ 2 * L + 4 * K ^ 2 * 1 + 10 * K * L + 2 * L ^ 2 + 8 * L ≤
          κ ^ 3 * L ^ 2 + 8 * κ ^ 2 * L ^ 2 + 4 * κ ^ 2 * L ^ 2 + 10 * κ * L ^ 2 + 2 * L ^ 2 +
          8 * L ^ 2 := by gcongr
      have x' : K * L ^ 2 ≤ κ * L ^ 2 := by gcongr
      have y : 0 ≤ κ * L ^ 2 := by positivity
      have y' : 0 ≤ (κ ^ 3 + 8 * κ ^ 2 + 4 * κ ^ 2 + 10 * κ + 2 + 8) * L ^ 2 := by positivity
      refine sub_abs (by positivity) (by positivity) ?_ ?_
      · rw [hB3]; linarith
      · rw [hB3]; linarith
    have p1 : |L ^ 2 * ((K ^ 3 + 8 * K ^ 2 * L + 4 * K ^ 2 + 10 * K * L + 2 * L ^ 2 + 8 * L) -
        K * L ^ 2)| ≤ L ^ 2 * (B3 * L ^ 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
      gcongr
    have p2 : 2 * k * L * (k * L ^ 3 / 2) ≤ |2 * K * L * den K L| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * K * L)]
      gcongr
    have p3 := frac_le p1 p2 (by positivity)
    rw [abs_mul, abs_of_nonneg n0]
    calc _ ≤ L ^ 2 * (B3 * L ^ 2) / (2 * k * L * (k * L ^ 3 / 2)) *
          (60 * ratio κ * κ * half L) := by
          have : funN K L ≤ 60 * ratio κ * κ * half L := n1.trans (by gcongr)
          gcongr
      _ = _ := by field_simp
  -- the term with `F`
  have t4 : |L ^ 2 * ((K ^ 2 + 8 * K * L + 8 * K + 16 * L + 16) - L ^ 2) /
      (2 * L * (K + L + 4) * den K L) * funF K L| ≤ B4 / k * (60 * κ) * half L := by
    have p : |(K ^ 2 + 8 * K * L + 8 * K + 16 * L + 16) - L ^ 2| ≤ B4 * L ^ 2 := by
      have x : K ^ 2 * 1 + 8 * K * L + 8 * K * 1 + 16 * L + 16 * 1 ≤
          κ ^ 2 * L ^ 2 + 8 * κ * L ^ 2 + 8 * κ * L ^ 2 + 16 * L ^ 2 + 16 * L ^ 2 := by gcongr
      have y' : 0 ≤ (κ ^ 2 + 8 * κ + 8 * κ + 16 + 16) * L ^ 2 := by positivity
      refine sub_abs (by positivity) (by positivity) ?_ ?_
      · rw [hB4]; linarith
      · rw [hB4]; linarith
    have p1 : |L ^ 2 * ((K ^ 2 + 8 * K * L + 8 * K + 16 * L + 16) - L ^ 2)| ≤
        L ^ 2 * (B4 * L ^ 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
      gcongr
    have p2 : 2 * L * L * (k * L ^ 3 / 2) ≤ |2 * L * (K + L + 4) * den K L| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * L * (K + L + 4))]
      gcongr
      linarith
    have p3 := frac_le p1 p2 (by positivity)
    rw [abs_mul, abs_of_nonneg f0]
    calc _ ≤ L ^ 2 * (B4 * L ^ 2) / (2 * L * L * (k * L ^ 3 / 2)) * (60 * κ * half L * L) := by
          have : funF K L ≤ 60 * κ * half L * L := f1.trans (by gcongr)
          gcongr
      _ = _ := by field_simp
  -- the terms with `Q`
  have t5 : |(K + 2) / (K * (K + 4)) * (funQ K L * L ^ 2 - loopJ K / 2)| ≤
      (κ + 2) / (4 * k) * (tailConst κ * 30) * half L := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (K + 2) / (K * (K + 4)))]
    have h3 : 4 * k ≤ K * (K + 4) := by nlinarith
    have hj := loopJ_pos hL0
    calc _ ≤ (κ + 2) / (4 * k) * (tailConst κ * (30 * half L)) := by
          have x : |funQ K L * L ^ 2 - loopJ K / 2| ≤ tailConst κ * (30 * half L) := by
            refine (funQ_sub hK hL0).trans ?_
            have := tailConst_mono hK.le h'
            have := loopJ_le_half hL0
            gcongr
          gcongr
      _ = _ := by ring
  have t6 : |funQ K L * (L ^ 2 / (K + L + 4))| ≤ 5 / 2 * ratio κ ^ 3 * half L := by
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ 5 / 2 * ratio κ ^ 3 / (L + 4) ^ 2 * ((L + 4) ^ 2 / (L + 4)) := by
          gcongr
          · linarith
          · linarith
      _ = 5 / 2 * ratio κ ^ 3 * (1 / (L + 4)) := by field_simp
      _ ≤ _ := by
          have := inv_le_half hL0
          gcongr
  rw [slope_X_eq hK hL0 hKL]
  have s6 : ∀ a b c d e f : ℝ, |a + b + c + d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
    intro a b c d e f
    have r1 := abs_sub (a + b + c + d - e) f
    have r2 := abs_sub (a + b + c + d) e
    have r3 := abs_add_le (a + b + c) d
    have r4 := abs_add_le (a + b) c
    have r5 := abs_add_le a b
    linarith
  refine (s6 _ _ _ _ _ _).trans ?_
  linarith

theorem half_anti {Λ : ℝ} (hL : 0 < L) (h : L ≤ Λ) : half Λ ≤ half L :=
  rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)

/-- **The derivative of `Q L² - J(K) / 2`**, for all `L ≠ K`. -/
theorem slope_X (hk : 0 < k) (hκ : k ≤ κ) : ∃ C, 0 ≤ C ∧ ∀ K L, k ≤ K → K ≤ κ → 0 < L →
    InnerDerivs K L → |derQ K L (funE K L) (funN K L) (funF K L) (funQ K L) * L ^ 2 -
      derJ K (loopJ K) / 2| ≤ C * half L := by
  have hκ0 := hk.trans_le hκ
  obtain ⟨C, hC, H⟩ := slope_X_large hk hκ
  obtain ⟨D, hD, G⟩ := slope_Q hκ0.le
  have hΛ : 0 < half (2 * κ + 1) := half_pos' (by linarith)
  refine ⟨C + (D + (κ + 4) / (4 * k)) / half (2 * κ + 1), by positivity,
    fun K L h h' hL hi => ?_⟩
  have hK := hk.trans_le h
  have hh := half_pos' hL
  rcases le_total (2 * κ + 1) L with hc | hc
  · refine (H K L h h' hc).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have q := G K L hK h' hL hi
    have j := slope_J hk h h'
    have q' : |derQ K L (funE K L) (funN K L) (funF K L) (funQ K L) * L ^ 2| ≤ D := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
      calc _ ≤ D / (L + 4) ^ 2 * (L + 4) ^ 2 := by
            gcongr
            linarith
        _ = D := by field_simp
    calc _ ≤ D + (κ + 4) / (4 * k) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_two]
          have := abs_nonneg (derJ K (loopJ K))
          linarith
      _ = (D + (κ + 4) / (4 * k)) / half (2 * κ + 1) * half (2 * κ + 1) :=
          (div_mul_cancel₀ _ hΛ.ne').symm
      _ ≤ (D + (κ + 4) / (4 * k)) / half (2 * κ + 1) * half L := by
          have := half_anti hL hc
          gcongr
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left hC

/-- **The derivative of `A`**; its formula has no pole on the diagonal. -/
theorem slope_A (hκ : 0 ≤ κ) : ∃ C, 0 ≤ C ∧ ∀ K L, 0 < K → K ≤ κ → 0 < L →
    |derA K L (funE K L) (funN K L) (funQ K L) (loopJ K)| ≤ C * half L := by
  have ha := ratio_pos hκ
  have ht := tailConst_pos hκ
  refine ⟨tailConst κ * 30 + 15 * ratio κ + 60 * ratio κ + 10 * ratio κ ^ 3, by positivity,
    fun K L hK h hL => ?_⟩
  have hh := half_pos' hL
  have hj := loopJ_pos hL
  obtain ⟨e0, e1⟩ := E_half hK.le h hL
  obtain ⟨n0, n1⟩ := N_half hK.le h hL
  obtain ⟨q0, q1⟩ := Q_half hK.le h hL
  have x1 : |funQ K L * L ^ 2 - loopJ K / 2| ≤ tailConst κ * (30 * half L) := by
    refine (funQ_sub hK hL).trans ?_
    have := tailConst_mono hK.le h
    have := loopJ_le_half hL
    gcongr
  have x2 : funN K L / K ≤ 60 * ratio κ * half L := by
    rw [div_le_iff₀ hK]
    linarith
  have x3 : 4 * L * funQ K L ≤ 10 * ratio κ ^ 3 * half L := by
    calc _ ≤ 4 * (L + 4) * (5 / 2 * ratio κ ^ 3 / (L + 4) ^ 2) := by
          gcongr
          linarith
      _ = 10 * ratio κ ^ 3 * (1 / (L + 4)) := by field_simp; norm_num
      _ ≤ _ := by
          have := inv_le_half hL
          gcongr
  have y2 : 0 ≤ funN K L / K := by positivity
  have y3 : 0 ≤ 4 * L * funQ K L := by positivity
  have e : derA K L (funE K L) (funN K L) (funQ K L) (loopJ K) =
      (funQ K L * L ^ 2 - loopJ K / 2) + funE K L - funN K L / K + 4 * L * funQ K L := by
    unfold derA
    ring
  obtain ⟨z1, z2⟩ := abs_le.1 x1
  rw [e]
  have w1 : 0 ≤ ratio κ * half L := by positivity
  have w2 : 0 ≤ ratio κ ^ 3 * half L := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

end QED.FourLoop.DressedLoop.Num.Outer

end
