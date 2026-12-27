/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedRows
public import QED.FourLoop.SetOneD.Num.RestConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The row of the loops with two photons

`parts_zero`: the row `0` of `Parts` for `reduction ρ z` follows from the sum of the loops with two
photons in terms of the old labels (`wordRow`), up to a polynomial `A + B s`. The constants `A` and
`B` are given by `two_constants`.

The tables of that sum are polynomials in `s` and `ε = (4 - d) / 2`. `flipU` rewrites them as
polynomials in `d - 4` and `s`.
-/

@[expose] public section

open Filter Topology
open QED.DimReg.GaussCert QED.Algebra.CompactCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.FourLoop.QuenchedLoop.Electron
open QED.DimReg (loopBlock)
open QED.FourLoop.QuenchedLoop.Num.OneLoop

namespace QED.FourLoop.QuenchedLoop.Num.Red

/-! ### Polynomials in `s` and `ε` -/

/-- One coefficient: the member `i` of each list, times `(-1) ^ i 2 ^ (n - i)`. -/
def flipR (n i : ℕ) (C : List (List ℤ)) : List ℤ :=
  C.map fun r => r.getD i 0 * ((-1) ^ i * 2 ^ (n - i))

/-- The polynomial `2 ^ n C` in `d - 4` and `s`, for a polynomial `C` in `s` and `ε` of degree at
most `n` in `ε`. -/
def flipU (n : ℕ) (C : List (List ℤ)) : List (List ℤ) :=
  (List.range (n + 1)).map fun i => flipR n i C

theorem pv_range (f : ℕ → List ℤ) (t s : ℝ) : ∀ n k : ℕ,
    t ^ k * pv ((List.range' k n).map f) t s = ∑ i ∈ Finset.range n, t ^ (k + i) * ev (f (k + i)) s
  | 0, k => by simp
  | n + 1, k => by
    rw [List.range'_succ, List.map_cons, pv_cons, Finset.sum_range_succ', mul_add, add_zero,
      ← mul_assoc, ← pow_succ, pv_range f t s n (k + 1), add_comm]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [show k + 1 + i = k + (i + 1) by omega]

theorem ev_sum (x : ℝ) : ∀ (r : List ℤ) (n : ℕ), r.length ≤ n →
    ev r x = ∑ i ∈ Finset.range n, (r.getD i 0 : ℤ) * x ^ i
  | [], n, _ => by simp [ev_nil]
  | c :: r, 0, h => by simp at h
  | c :: r, n + 1, h => by
    rw [ev_cons, Finset.sum_range_succ', ev_sum x r n (Nat.le_of_succ_le_succ h), Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    ring

theorem flip_row {n : ℕ} {r : List ℤ} (h : r.length ≤ n + 1) (t : ℝ) :
    ∑ i ∈ Finset.range (n + 1), t ^ i * ((r.getD i 0 : ℤ) * ((-1) ^ i * 2 ^ (n - i))) =
      2 ^ n * ev r (-t / 2) := by
  rw [ev_sum _ r (n + 1) h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : (2 : ℝ) ^ n = 2 ^ (n - i) * 2 ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]
  have h2 : (-t / 2) ^ i = (-1) ^ i * t ^ i / 2 ^ i := by rw [div_pow, neg_pow t]
  rw [h2, h1]
  field_simp

theorem flipU_val {n : ℕ} {C : List (List ℤ)} (h : ∀ r ∈ C, r.length ≤ n + 1) (t s : ℝ) :
    pv (flipU n C) t s = 2 ^ n * pv C s (-t / 2) := by
  have h1 := pv_range (fun i => flipR n i C) t s (n + 1) 0
  rw [pow_zero, one_mul, ← List.range_eq_range'] at h1
  rw [flipU, h1]
  simp only [zero_add]
  clear h1
  induction C with
  | nil => simp [flipR, ev_nil]
  | cons r C ih =>
    have h2 := flip_row (h r List.mem_cons_self) t
    have h3 := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    have h4 : ∀ i, ev (flipR n i (r :: C)) s =
        (r.getD i 0 : ℤ) * ((-1) ^ i * 2 ^ (n - i)) + s * ev (flipR n i C) s := fun i => by
      rw [flipR, List.map_cons, ev_cons, flipR]; push_cast; ring
    rw [pv_cons, mul_add, ← h2, mul_left_comm, ← h3, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h4]
    ring

theorem epsAt_eq (d : ℝ) : epsAt d = -(d - 4) / 2 := by rw [epsAt]; ring

/-- Multiplication with a power of `s`. -/
theorem pv_shift (v : ℕ) (C : List (List ℤ)) (s ε : ℝ) :
    pv (List.replicate v [] ++ C) s ε = s ^ v * pv C s ε := by
  induction v with
  | zero => simp
  | succ v ih => rw [List.replicate_succ, List.cons_append, pv_cons, ih, ev_nil]; ring

/-! ### The data -/

/-- The polynomial in front of the sum: `2 ^ 17 wordDen` is this product. -/
def wordFc : Fc := (49152, [4, 0, 1, 2, 3, 0, 3, 2, 0, 1, 2, 0, 1, 0, 0, 0, 2, 1, 1])

/-- The first coefficients of the expansion of the sum: numerator and denominator for each of the
three vacuum integrals. -/
def firstTab : List (List (ℕ × ℕ × ℤ) × Fc) := [([(0, 0, 576059904), (1, 0, -2303216352), (2, 0,
  4216356432), (3, 0, -4689517808), (4, 0, 3543219512), (5, 0, -1924099558), (6, 0, 773595625),
  (7, 0, -233276436), (8, 0, 52740003), (9, 0, -8819158), (10, 0, 1058383), (11, 0, -86144), (12,
  0, 4253), (13, 0, -96)], (-384, [1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 2])), ([(0, 0,
  952320), (1, 0, -2829696), (2, 0, 3651760), (3, 0, -2683368), (4, 0, 1236100), (5, 0, -369898),
  (6, 0, 71864), (7, 0, -8737), (8, 0, 603), (9, 0, -18)], (-8, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1,
  0, 0, 1, 1])), ([(0, 0, -9999360), (1, 0, 27243328), (2, 0, -32137096), (3, 0, 21445692), (4, 0,
  -8892774), (5, 0, 2370229), (6, 0, -405194), (7, 0, 42752), (8, 0, -2520), (9, 0, 63)], (-256,
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2]))]

/-- The indices of the three vacuum integrals. -/
def vacIdx : List ℕ := [27487790967, restOff + 164926748535, restOff + 508524132215]

/-- The term of the vacuum integral `v`. -/
noncomputable def vacItem (q : Fc) (v : ℕ) : Mt × Row :=
  let r := firstTab.getD v ([], (1, []))
  ((q.cut (48 * r.2.1, r.2.2)).mt (-1) r.1 [[1]], [(vacIdx.getD v 0, pOne)])

/-- The denominator `48 s ^ 4 wordDen`, with the powers of two of `flipU`. -/
def sumFc : Fc := (48 * 32 * wordFc.1, match wordFc.2 with
  | a :: b :: x => a :: (b + 4) :: x
  | x => x)

/-- The terms of the sum of the loops with two photons, times `q`. -/
noncomputable def zeroItems (q : Fc) : List (Mt × Row) :=
  (wordRow.map fun e => ((q.cut sumFc).mt 1 pOne (flipU 22 (List.replicate e.2.1 [] ++ e.2.2)),
    [(masterKey e.1, pOne)])) ++ [vacItem q 0, vacItem q 1, vacItem q 2]

/-- The common denominator. -/
def zeroDen : Fc := (75497472, [4, 5, 1, 2, 5, 1, 3, 2, 1, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1])

/-- The tree of the labels. -/
def zeroTree : T := .nd 1126999623543 (.nd 645963151223 (.nd 371085178743 (.nd 96207275895 (.nd
  96207271799 (.nd 27487790967 (.lf 27487790967 0 0) (.lf 96207271799 0 0)) (.nd 96207271815 (.lf
  96207271815 0 0) (.lf 96207275895 0 0))) (.nd 233646225271 (.nd 164926748535 (.lf 164926748535 0
  0) (.lf 233646225271 0 0)) (.nd 233646229367 (.lf 233646229367 0 0) (.lf 371085178743 0 0))))
  (.nd 439804663671 (.nd 439804659575 (.nd 439804655479 (.lf 439804655479 0 0) (.lf 439804659575 0
  0)) (.nd 439804659847 (.lf 439804659847 0 0) (.lf 439804663671 0 0))) (.nd 508524136583 (.nd
  508524132215 (.lf 508524132215 0 0) (.lf 508524136583 0 0)) (.nd 577243674487 (.lf 577243674487
  0 0) (.lf 645963151223 0 0))))) (.nd 852121581431 (.nd 645963221111 (.nd 645963216759 (.nd
  645963155319 (.lf 645963155319 0 0) (.lf 645963216759 0 0)) (.nd 645963217015 (.lf 645963217015
  0 0) (.lf 645963221111 0 0))) (.nd 714682697847 (.nd 714682693751 (.lf 714682693751 0 0) (.lf
  714682697847 0 0)) (.nd 714682759287 (.lf 714682759287 0 0) (.lf 852121581431 0 0)))) (.nd
  1058280077175 (.nd 852121651319 (.nd 852121646967 (.lf 852121646967 0 0) (.lf 852121651319 0 0))
  (.nd 1058280011639 (.lf 1058280011639 0 0) (.lf 1058280077175 0 0))) (.nd 1126999558007 (.nd
  1058280081271 (.lf 1058280081271 0 0) (.lf 1126999558007 0 0)) (.nd 1126999562103 (.lf
  1126999562103 0 0) (.lf 1126999623543 0 0)))))) (.nd 2363984672631 (.nd 1745475827575 (.nd
  1401878443895 (.nd 1333157918583 (.nd 1264438441847 (.lf 1264438441847 0 0) (.lf 1333157918583 0
  0)) (.nd 1333157988215 (.lf 1333157988215 0 0) (.lf 1401878443895 0 0))) (.nd 1470599034743 (.nd
  1401879558007 (.lf 1401879558007 0 0) (.lf 1470599034743 0 0)) (.nd 1676756350839 (.lf
  1676756350839 0 0) (.lf 1745475827575 0 0)))) (.nd 2020354783095 (.nd 1745476876151 (.nd
  1745475831671 (.lf 1745475831671 0 0) (.lf 1745476876151 0 0)) (.nd 2020353734519 (.lf
  2020353734519 0 0) (.lf 2020354783095 0 0))) (.nd 2226513213303 (.nd 2226512164727 (.lf
  2226512164727 0 0) (.lf 2226513213303 0 0)) (.nd 2295231641463 (.lf 2295231641463 0 0) (.lf
  2363984672631 0 0))))) (.nd 2570126325623 (.nd 2501406848887 (.nd 2432688420727 (.nd
  2432687372151 (.lf 2432687372151 0 0) (.lf 2432688420727 0 0)) (.nd 2432704149367 (.lf
  2432704149367 0 0) (.lf 2501406848887 0 0))) (.nd 2501406852983 (.nd 2501406849143 (.lf
  2501406849143 0 0) (.lf 2501406852983 0 0)) (.nd 2501423626103 (.lf 2501423626103 0 0) (.lf
  2570126325623 0 0)))) (.nd 2845272668023 (.nd 2707565279095 (.nd 2570126329719 (.lf
  2570126329719 0 0) (.lf 2707565279095 0 0)) (.nd 2707565344631 (.lf 2707565344631 0 0) (.lf
  2845272668023 0 0))) (.nd 2982980056951 (.nd 2982711621495 (.lf 2982711621495 0 0) (.lf
  2982980056951 0 0)) (.nd 35349298837367 (.lf 35349298837367 0 0) (.lf 35692896221047 0 0))))))

/-! ### The checks -/

theorem zero_check : linK 165 39 zeroTree fac₂ (zeroItems zeroDen ++ masterItems zeroDen 0) =
    true := by
  decide +kernel

theorem zero_ok : (masterOk zeroDen 0 && (zeroDen.dvd sumFc &&
    (List.range 3).all fun v => zeroDen.dvd (48 * (firstTab.getD v ([], (1, []))).2.1,
      (firstTab.getD v ([], (1, []))).2.2))) = true := by
  decide +kernel

theorem word_lengths : (∀ r ∈ wordDen, r.length ≤ 17 + 1) ∧
    ∀ e ∈ wordRow, IsPlain (masterKey e.1) ∧ ∀ r ∈ e.2.2, r.length ≤ 22 + 1 := by
  decide +kernel

theorem tab_lengths : (∀ v : Fin 3, ((wordTab v).getD 1 []).length ≤ 21 + 1) ∧
    (masterDen.getD 0 []).length ≤ 10 + 1 ∧ (masterDen.getD 1 []).length ≤ 5 + 1 := by
  decide +kernel

theorem word_check : linK 165 39 (.lf 0 0 0) fac₂ [(⟨1, pOne, flipU 17 wordDen, []⟩, [(0, pOne)]),
    (⟨Int.neg wordFc.1, pOne, [[1]], wordFc.2⟩, [(0, pOne)])] = true := by
  decide +kernel

/-- The factors for the coefficients at `s = 0`: the two denominators, and `fac₂`. -/
def tabFac : List (List (List ℤ)) :=
  flipU 10 [masterDen.getD 0 []] :: flipU 5 [masterDen.getD 1 []] :: fac₂

/-- The comparison of the coefficient of the vacuum integral `v` with its reduced form. -/
def tabItems (v : Fin 3) : List (Mt × Row) :=
  let r := firstTab.getD v ([], (1, []))
  [(⟨r.2.1, pOne, flipU 21 [(wordTab v).getD 1 []], 0 :: 0 :: r.2.2⟩, [(0, pOne)]),
    (⟨-64, r.1, [[1]], [1, 1]⟩, [(0, pOne)])]

theorem tab_check : ∀ v, linK 250 60 (.lf 0 0 0) tabFac (tabItems v) = true := by decide +kernel

/-! ### The row -/

theorem word_den (d s : ℝ) : 2 ^ 17 * pv wordDen s (epsAt d) = wordFc.val d s := by
  have h1 := linK_ok word_check d s fun _ => 1
  have h2 : ((Int.neg wordFc.1 : ℤ) : ℝ) = -(wordFc.1 : ℝ) := Int.cast_neg _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Mt.val, Row.val,
    pOne_val, unit_val, mon_nil, h2, flipU_val word_lengths.1] at h1
  push_cast at h1
  rw [epsAt_eq, Fc.val]
  linear_combination h1

theorem tab_val (v : Fin 3) (d s : ℝ) : ev ((wordTab v).getD 1 []) (epsAt d) *
    (firstTab.getD v ([], (1, []))).2.val d s =
      evL (firstTab.getD v ([], (1, []))).1 d s * denV (masterDen.take 2) (epsAt d) := by
  have h1 := linK_ok (tab_check v) d s fun _ => 1
  have e1 : ∀ (r : List ℤ) (x : ℝ), pv [r] x (epsAt d) = ev r (epsAt d) := fun r x => by
    simp [pv_cons]
  have e2 : ∀ (n : ℕ) (r : List ℤ), r.length ≤ n + 1 →
      pv (flipU n [r]) (d - 4) s = 2 ^ n * ev r (epsAt d) := fun n r h => by
    rw [flipU_val (fun r' h' => by rw [List.mem_singleton.1 h']; exact h), ← epsAt_eq, e1]
  have e3 : denV (masterDen.take 2) (epsAt d) =
      ev (masterDen.getD 0 []) (epsAt d) * ev (masterDen.getD 1 []) (epsAt d) := by
    simp [denV, masterDen]
  have e4 : ∀ a b x, mon tabFac (a :: b :: x) (d - 4) s =
      (2 ^ 10 * ev (masterDen.getD 0 []) (epsAt d)) ^ a *
        ((2 ^ 5 * ev (masterDen.getD 1 []) (epsAt d)) ^ b * mon fac₂ x (d - 4) s) := by
    intro a b x
    rw [← e2 10 _ tab_lengths.2.1, ← e2 5 _ tab_lengths.2.2]
    rfl
  simp only [tabItems, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Mt.val, Row.val,
    pOne_val, unit_val, e4, e2 21 _ (tab_lengths.1 v), mon_nil] at h1
  push_cast at h1
  rw [e3, Fc.val]
  linear_combination h1 / 2 ^ 21

theorem sumFc_val (d s : ℝ) : sumFc.val d s = 48 * 32 * s ^ 4 * wordFc.val d s := by
  have e : ∀ (c : ℤ) a b x, Fc.val (48 * 32 * c, a :: (b + 4) :: x) d s =
      48 * 32 * s ^ 4 * Fc.val (c, a :: b :: x) d s := by
    intro c a b x
    have h1 : pv [[0, 1]] (d - 4) s = s := by simp [pv_cons, ev_cons, ev_nil]
    change ((48 * 32 * c : ℤ) : ℝ) * (_ ^ a * (pv [[0, 1]] (d - 4) s ^ (b + 4) * _)) =
      _ * (c * (_ ^ a * (pv [[0, 1]] (d - 4) s ^ b * _)))
    rw [h1, pow_add]
    push_cast
    ring
  exact e _ _ _ _

/-- The determinant does not vanish for three massive tadpoles. -/
theorem full_cube : TwoLoop.Full cube.sector.loops cube.sector.lines := by
  obtain ⟨-, W, P, -, hx⟩ := OneWord.rows_of_prob Rel.same_sectors (fun _ => Rel.prob_sq)
    (k := 0) (by decide) Rel.fams0 (S := cube.sector) (by decide +kernel) (.inl one_pos)
  intro x hx'
  have h1 := (hx x hx').1
  change (loopBlock (Label.form ⟨3, cube.sector.lines, cube.sector.dots⟩ (pad 0 x))).det = _ at h1
  rw [TwoLoop.form_dots 3 cube.sector.lines cube.sector.dots [] x] at h1
  change (loopBlock (Label.form ⟨3, cube.sector.lines, []⟩ (pad 0 x))).det ≠ 0
  rw [h1]
  exact (P.U_pos hx').ne'

theorem vacuum_val (d s : ℝ) : ∀ v : Fin 3, allVal d s (vacIdx.getD v 0) = vacuum d v := by
  have e (κ : ℕ) : allVal d s (restOff + κ) =
      Point.val ⟨Rel.unpack Rel.sectors κ, true⟩ d s := by
    have h : ¬ restOff + κ < restOff := by omega
    rw [allVal, ite_eq_right h, Nat.add_sub_cancel_left]
  intro v
  fin_cases v
  · have h1 : IsPlain 27487790967 := by decide +kernel
    change allVal d s 27487790967 = _
    rw [h1.val]
    have h2 := TwoLoop.val_still (l := cube) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) full_cube d s
    change cube.val d s / _ = cube.val d 0 / _
    rw [h2]
    rfl
  · exact e _
  · exact e _

/-- **The terms of the sum of the loops with two photons**, from the sum in terms of the old labels
and the constants. -/
theorem zero_sum {d s F B : ℝ} (hq : zeroDen.val d s ≠ 0)
    (hD : denV (masterDen.take 2) (epsAt d) ≠ 0)
    (h : s ^ 3 * pv wordDen s (epsAt d) * (48 * (s * F + 0 + B * s)) = masterSum wordRow d s)
    (hB : 48 * B = firstCoeff wordTab d) :
    sumI (zeroItems zeroDen) d s (allVal d s) = zeroDen.val d s * F := by
  have hk := zero_ok
  simp only [Bool.and_eq_true] at hk
  have h1 := Fc.cut_mul hk.2.1 d s
  have h2 : sumFc.val d s ≠ 0 := fun h => hq (by rw [← h1, h, mul_zero])
  have h3 : sumI (wordRow.map fun e => ((zeroDen.cut sumFc).mt 1 pOne
      (flipU 22 (List.replicate e.2.1 [] ++ e.2.2)), [(masterKey e.1, pOne)])) d s (allVal d s) =
        (zeroDen.cut sumFc).val d s * (2 ^ 22 * masterSum wordRow d s) := by
    have h4 := word_lengths.2
    rw [masterSum]
    generalize wordRow = L at h4 ⊢
    induction L with
    | nil => simp [sumI]
    | cons e L ih =>
      have h5 : ∀ r ∈ List.replicate e.2.1 [] ++ e.2.2, r.length ≤ 22 + 1 := by
        intro r hr
        rcases List.mem_append.1 hr with hr | hr
        · rw [List.eq_of_mem_replicate hr]; exact Nat.zero_le _
        · exact (h4 e List.mem_cons_self).2 r hr
      rw [List.map_cons, sumI_cons, ih fun e he => h4 e (List.mem_cons_of_mem _ he), Fc.mt_val,
        pOne_val, flipU_val h5, pv_shift, Row.val_one, (h4 e List.mem_cons_self).1.val, ← epsAt_eq,
        List.map_cons, List.sum_cons]
      change _ = _ * (2 ^ 22 * (_ * _ * pval d s (masterKey e.1) + _))
      push_cast
      ring
  have h5 : ∀ v : Fin 3, (vacItem zeroDen v).1.val fac₂ d s *
      Row.val (vacItem zeroDen v).2 d s (allVal d s) = -(zeroDen.val d s * (vacuum d v *
        (ev ((wordTab v).getD 1 []) (epsAt d) / denV (masterDen.take 2) (epsAt d)) / 48)) := by
    intro v
    have h6 := Fc.cut_mul (List.all_eq_true.1 hk.2.2 v (List.mem_range.2 v.2)) d s
    have h7 : Fc.val (48 * (firstTab.getD v ([], (1, []))).2.1,
        (firstTab.getD v ([], (1, []))).2.2) d s =
          48 * (firstTab.getD v ([], (1, []))).2.val d s := by
      rw [Fc.val, Fc.val]; push_cast; ring
    rw [h7] at h6
    have h8 : (firstTab.getD v ([], (1, []))).2.val d s ≠ 0 := fun h => hq (by
      rw [← h6, h, mul_zero, mul_zero])
    have h9 := tab_val v d s
    rw [vacItem]
    dsimp only
    rw [Fc.mt_val, unit_val, Row.val_one, vacuum_val, ← h6]
    field_simp
    push_cast
    linear_combination (zeroDen.cut (48 * (firstTab.getD v ([], (1, []))).2.1,
        (firstTab.getD v ([], (1, []))).2.2)).val d s * vacuum d v * h9
  have h6 : sumI [vacItem zeroDen 0, vacItem zeroDen 1, vacItem zeroDen 2] d s (allVal d s) =
      -(zeroDen.val d s * B) := by
    have h7 : B = firstCoeff wordTab d / 48 := by rw [← hB]; ring
    rw [sumI_cons, sumI_cons, sumI_cons, sumI_nil, h7, firstCoeff, Fin.sum_univ_three]
    have a0 := h5 0
    have a1 := h5 1
    have a2 := h5 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at a0 a1 a2
    rw [a0, a1, a2]
    ring
  rw [zeroItems, sumI_append, h3, h6, ← h, ← h1, sumFc_val, ← word_den]
  ring

/-- **The row `0`** of the four sums, from the sum of the loops with two photons in terms of the
old labels up to a polynomial `A + B s`. -/
theorem parts_zero (ρ : ℝ → ℝ) (z : ℝ) (h1 : MasterEquations)
    (h2 : ∀ᶠ d in toFour, ∃ A B : ℝ, ∀ s, 0 < s → s ^ 3 * pv wordDen s (epsAt d) *
      (48 * (s * photonTwo (only · 0) d s + A + B * s)) = masterSum wordRow d s) :
    Near fun d s => bareLoop oneTableD d s 0 =
      ∑ a, (reduction ρ z).P d s 0 a * ((reduction ρ z).point a).val d s := by
  have h3 : ∀ᶠ d in toFour, ∀ s, 0 < s → ∃ B : ℝ, denV (masterDen.take 2) (epsAt d) ≠ 0 ∧
      s ^ 3 * pv wordDen s (epsAt d) * (48 * (s * photonTwo (only · 0) d s + 0 + B * s)) =
        masterSum wordRow d s ∧ 48 * B = firstCoeff wordTab d := by
    filter_upwards [h2, two_constants h1,
      epsAt_tendsto_ne.eventually (eventually_masterRegular 0)] with d ⟨A, B, h⟩ h3 h4 s hs
    obtain ⟨rfl, hB⟩ := h3 A B (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => h s hs)
    refine ⟨B, fun h0 => h4.1 ?_, h s hs, hB⟩
    rw [denV, ← List.take_append_drop 2 masterDen, List.map_append, List.prod_append]
    exact mul_eq_zero_of_left h0 _
  have h4 : Near fun d s => 0 < s → ∃ B : ℝ, denV (masterDen.take 2) (epsAt d) ≠ 0 ∧
      s ^ 3 * pv wordDen s (epsAt d) * (48 * (s * photonTwo (only · 0) d s + 0 + B * s)) =
        masterSum wordRow d s ∧ 48 * B = firstCoeff wordTab d :=
    fun s₀ _ => (h3.prod_inl _).mono fun p h => h p.2
  refine ((near_dims.and near_fac₂).and h4).mono fun d s ⟨⟨⟨hd, hs⟩, h5⟩, h6⟩ => ?_
  obtain ⟨B, hD, h7, hB⟩ := h6 hs
  have hq : zeroDen.val d s ≠ 0 := mul_ne_zero (by norm_num [zeroDen]) (mon_ne h5 _)
  exact part_items ρ z 0 zero_check (Bool.and_eq_true _ _ ▸ zero_ok).1 hd hs hq
    (zero_sum hq hD h7 hB)

end QED.FourLoop.QuenchedLoop.Num.Red
