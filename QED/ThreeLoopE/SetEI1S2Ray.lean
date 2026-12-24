/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.WordExpansion
public import QED.Polylog.Basic
public import QED.Polylog.MovingWordSmall
public import QED.ThreeLoopE.SetEI1S2Data
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The function of the swap test S2, and its words on the ray `t = v q`, `q → 0`

A word in the letters `t, q, t + 1, q + 1, t q + t + q` is integrated from the base point
`t ≪ q ≪ 1`, first along `t = 0` in `q`, then along `q = const` in `t`: `s2Word`. On the second
segment the letters have the kernels `1 / t`, `1 / (t + 1)`, `1 / (t + q / (1 + q))`, on the first
one `1 / q` (letters `q` and `t q + t + q`) and `1 / (q + 1)`. `s2F` is the sum of the 201 terms.

The second part gives the behaviour of the words in `t` for `t = v q`, `q → 0`.
-/

@[expose] public section

open Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopE

/-- The letters on the segment `q = const`, for the variable `t`. -/
noncomputable def s2Let (q : ℝ) (i : ℕ) : ℝ := if i = 0 then 0 else if i = 2 then 1 else q / (1 + q)

/-- The part of a word on the segment `q = const`; outermost letter first. -/
noncomputable def s2InT (q t : ℝ) (w : List ℕ) : ℝ :=
  if ∀ i ∈ w, i = 0 ∨ i = 2 ∨ i = 4 then mword (w.map (s2Let q)) t else 0

/-- The part of a word on the segment `t = 0`; outermost letter first. -/
noncomputable def s2InQ (q : ℝ) (w : List ℕ) : ℝ :=
  if ∀ i ∈ w, i = 1 ∨ i = 3 ∨ i = 4 then mword (w.map fun i => if i = 3 then 1 else 0) q else 0

/-- A word of the table, innermost letter first. -/
noncomputable def s2Word (w : List ℕ) (t q : ℝ) : ℝ := mwordConv (s2InT q t) (s2InQ q) w.reverse

/-- A sum of words with coefficients in the span of `1`, `ζ(2)`, `ζ(3)`. -/
noncomputable def s2Sum (L : List (List ℕ × ℤ × ℤ × ℤ)) (t q : ℝ) : ℝ :=
  (L.map fun p => (p.2.1 + p.2.2.1 * (π ^ 2 / 6) + p.2.2.2 * zeta3) * s2Word p.1 t q).sum

/-- **The function of the swap test S2**: 201 terms, three prefactors. -/
noncomputable def s2F (t q : ℝ) : ℝ :=
  t / (2 * t ^ 2 * q + 2 * t ^ 2 + 4 * t * q + 2 * t + 2 * q) * s2Sum s2WordsA t q +
    q / (2 * t * q + 2 * t + 2 * q) * s2Sum s2WordsB t q + t / (2 * t + 2) * s2Sum s2WordsC t q

/-! ### Words on the ray -/

/-- Limit of the part in `t`, as a word in `v = exp T`; the letter `t + 1` disappears. -/
noncomputable def s2RayT (T : ℝ) (u : List ℕ) : ℝ :=
  if ∀ i ∈ u, i = 0 ∨ i = 4 then mword (u.map fun i => if i = 4 then 1 else 0) (exp T) else 0

/-- Change of the base point from `t` to `v`. -/
noncomputable def s2RayZ (Y : ℝ) (u : List ℕ) : ℝ :=
  if ∀ i ∈ u, i = 0 then (-Y) ^ u.length / (u.length.factorial : ℝ) else 0

/-- The kernels on the ray. -/
noncomputable def s2RayK (i : ℕ) (T : ℝ) : ℝ :=
  if i = 0 then 1 else if i = 4 then exp T * (exp T + 1)⁻¹ else 0

theorem s2_nonneg (u : List ℕ) (k : ℕ) :
    ∀ r ∈ u.map (fun i => if i = k then (1 : ℝ) else 0), 0 ≤ r :=
  fun r hr => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    split_ifs <;> simp

/-- A word with an exponential argument. -/
theorem s2_mword_exp {a : ℝ} {w : List ℝ} (hw : ∀ r ∈ a :: w, 0 ≤ r) (X : ℝ) :
    HasDerivAt (fun X => mword (a :: w) (exp X)) (exp X * (exp X + a)⁻¹ * mword w (exp X)) X :=
  ((mword_hasDerivAt hw (exp_pos X)).comp X (hasDerivAt_exp X)).congr_deriv (by ring)

theorem s2RayT_cons {i : ℕ} (hi : i = 0 ∨ i = 2 ∨ i = 4) (u : List ℕ) (T : ℝ) :
    HasDerivAt (fun T => s2RayT T (i :: u)) (s2RayK i T * s2RayT T u) T := by
  by_cases h : ∀ j ∈ i :: u, j = 0 ∨ j = 4
  · have hu : ∀ j ∈ u, j = 0 ∨ j = 4 := fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [s2RayT, ite_eq_left h, ite_eq_left hu]
    refine (s2_mword_exp (s2_nonneg (i :: u) 4) T).congr_deriv ?_
    rcases h i List.mem_cons_self with rfl | rfl <;> simp [s2RayK]
  · simp only [s2RayT, ite_eq_right h]
    refine (hasDerivAt_const T (0 : ℝ)).congr_deriv ?_
    by_cases hu : ∀ j ∈ u, j = 0 ∨ j = 4
    · have : i = 2 := by
        by_contra h2
        exact h (List.forall_mem_cons.2 ⟨by omega, hu⟩)
      simp [s2RayK, this]
    · simp [hu]

/-- Limit of a word in `t` on the ray. -/
noncomputable def s2Ray (T Y : ℝ) (w : List ℕ) : ℝ := mwordConv (s2RayT T) (s2RayZ Y) w

theorem s2Ray_cons {i : ℕ} (hi : i = 0 ∨ i = 2 ∨ i = 4) (w : List ℕ) (T Y : ℝ) :
    HasDerivAt (fun T => s2Ray T Y (i :: w)) (s2RayK i T * s2Ray T Y w) T := by
  have h := mwordConv_hasDerivAt (F := fun T u => s2RayT T (i :: u)) (g := s2RayZ Y) (w := w)
    (x := T) fun u _ _ => s2RayT_cons hi u T
  rw [mwordConv_mul] at h
  refine (h.const_add (s2RayZ Y (i :: w))).congr_of_eventuallyEq (Eventually.of_forall fun T => ?_)
  simp [s2Ray, mwordConv, s2RayT]

/-- Words in the letter `t` only. -/
theorem s2Ray_zeros {w : List ℕ} (hw : ∀ i ∈ w, i = 0) (Y T : ℝ) :
    s2Ray T Y w = (T - Y) ^ w.length / (w.length.factorial : ℝ) := by
  induction w generalizing T with
  | nil => simp [s2Ray, mwordConv, s2RayT, s2RayZ]
  | cons i w ih =>
    obtain ⟨rfl, hw'⟩ := List.forall_mem_cons.1 hw
    have hd (T : ℝ) : HasDerivAt (fun T => s2Ray T Y (0 :: w) -
        (T - Y) ^ (w.length + 1) / ((w.length + 1).factorial : ℝ)) 0 T := by
      refine ((s2Ray_cons (.inl rfl) w T Y).fun_sub ((((hasDerivAt_id' T).sub_const Y).fun_pow
        (w.length + 1)).div_const _)).congr_deriv ?_
      rw [ih hw', Nat.factorial_succ]
      push_cast
      simp only [s2RayK, ite_true]
      field_simp
      simp
    have h0 := is_const_of_deriv_eq_zero (fun T => (hd T).differentiableAt)
      (fun T => (hd T).deriv) T 0
    have h1 : s2Ray 0 Y (0 :: w) = s2RayZ Y (0 :: w) := by
      rw [s2Ray, mwordConv, mwordConv_congr (f' := fun u => 0 * u.length) (g' := s2RayZ Y),
        mwordConv_mul]
      · simp [s2RayT]
      · intro u v huv
        have hu : ∀ i ∈ u, i = 0 := fun i hi => hw' i (huv ▸ List.mem_append_left _ hi)
        have h2 : MwordZeros (0 : ℝ)
            ((0 :: u).map fun i => if i = 4 then (1 : ℝ) else 0) := fun r hr => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
          simp [show i = 0 from (List.mem_cons.1 hi).elim id (hu i)]
        rw [s2RayT, exp_zero, mword, mwordK_of_zeros h2]
        simp
    simp only [h1, s2RayZ, ite_eq_left hw, List.length_cons, zero_sub, sub_self] at h0
    rw [List.length_cons]
    linarith

/-- The words on the ray are ray terms of slope one. -/
theorem s2Ray_grow (w : List ℕ) {a : ℝ} (ha : 0 < a) :
    WexpFam a fun X Y => s2Ray (X + 1 * Y) Y w := by
  refine mwordConv_rec (β := ℝ × ℝ) (P := fun G => WexpFam a fun X Y => G (X, Y))
    (fun _ _ => WexpFam.add) (F := fun p u => s2RayT (p.1 + 1 * p.2) u)
    (G := fun p v => s2RayZ p.2 v) fun u v _ => ?_
  by_cases hu : ∀ i ∈ u, i = 0 ∨ i = 4
  · by_cases hv : ∀ i ∈ v, i = 0
    · have h := wexp_word (M := {0}) rfl
          (w := u.map fun i _ => if i = 4 then 1 else 0) fun c hc => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
        by_cases h4 : i = 4
        · simpa [h4] using Or.inr wexpLetter_one
        · simp [h4]
      have h2 := wexpFam_ray (h.restrict.mul (.const ((-1) ^ v.length / (v.length.factorial : ℝ))))
        v.length 1 ha
      refine cast (congrArg _ (funext₂ fun X Y => ?_)) h2
      simp only [s2RayT, s2RayZ, ite_eq_left hu, ite_eq_left hv, List.map_map, Function.comp_def]
      rw [neg_pow]
      ring
    · simpa only [s2RayZ, ite_eq_right hv, mul_zero] using WexpFam.of_poly .zero
  · simpa only [s2RayT, ite_eq_right hu, zero_mul] using WexpFam.of_poly .zero

/-- Comparison of the kernels on the ray, `t = exp X`, `q = exp (-Y)`. -/
theorem s2_kernel_sub {i : ℕ} (hi : i = 0 ∨ i = 2 ∨ i = 4) {b : ℝ} (hb : 0 ≤ b) :
    WexpRateAt 1 1 b fun X Y => exp X * (exp X + s2Let (exp (-Y)) i)⁻¹ - s2RayK i (X + 1 * Y) := by
  refine fun ε h0 h1 => ⟨2, zero_le_two, fun X Y hY => ?_⟩
  have hX := exp_pos X
  have hq := exp_pos (-Y)
  have hq1 : exp (-Y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  suffices h : |exp X * (exp X + s2Let (exp (-Y)) i)⁻¹ - s2RayK i (X + 1 * Y)| ≤
      2 * min (exp X) 1 by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hb' := mul_nonneg hb hY
    rcases le_total X 0 with h | h
    · exact (min_le_left _ _).trans (exp_le_exp.2 (by nlinarith))
    · exact (min_le_right _ _).trans (one_le_exp (by nlinarith))
  rcases hi with rfl | rfl | rfl
  · simp only [s2Let, s2RayK, ite_true, add_zero, mul_inv_cancel₀ hX.ne', sub_self, abs_zero]
    positivity
  · have : exp X * (exp X + 1)⁻¹ ≤ min (exp X) 1 := by
      rw [← div_eq_mul_inv]
      exact le_min (div_le_self hX.le (by linarith)) ((div_le_one (by positivity)).2 (by linarith))
    simp only [s2Let, s2RayK, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ite_true, ite_false, sub_zero]
    rw [abs_of_pos (by positivity)]
    linarith [exp_pos X, this.trans (le_mul_of_one_le_left (by positivity) one_le_two)]
  · set q := exp (-Y)
    have e : exp (X + 1 * Y) = exp X / q := by rw [← exp_sub]; ring_nf
    simp only [s2Let, s2RayK, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ite_true, ite_false, e]
    rw [show exp X * (exp X + q / (1 + q))⁻¹ - exp X / q * (exp X / q + 1)⁻¹ =
      exp X * q ^ 2 / ((exp X * (1 + q) + q) * (exp X + q)) by field_simp; ring,
      abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    rcases min_cases (exp X) 1 with ⟨h, _⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith [mul_pos hX hq,
      mul_pos (mul_pos hX hX) hq, mul_pos (mul_pos hX hq) hq, mul_pos hq hq, mul_pos hX hX]

/-- **Words in `t` on the ray**: the difference is `O(t ^ ε q ^ (-b))` for all `ε < 1`, `b > 0`. -/
theorem s2_ray_word {w : List ℕ} (hw : ∀ i ∈ w, i = 0 ∨ i = 2 ∨ i = 4) {b : ℝ} (hb : 0 < b) :
    WexpRateAt 1 1 b fun X Y =>
      mword (w.map (s2Let (exp (-Y)))) (exp X) - s2Ray (X + 1 * Y) Y w := by
  have hc (Y : ℝ) (w : List ℕ) : ∀ r ∈ w.map (s2Let (exp (-Y))), 0 ≤ r := fun r hr => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    unfold s2Let
    split_ifs <;> positivity
  induction w generalizing b with
  | nil => exact fun ε _ _ => ⟨0, le_rfl, fun X Y _ => by simp [s2Ray, mwordConv, s2RayT, s2RayZ]⟩
  | cons i w ih =>
    obtain ⟨hi, hw'⟩ := List.forall_mem_cons.1 hw
    have hone : WexpGrow 0 fun X Y => exp X * (exp X + s2Let (exp (-Y)) i)⁻¹ := fun ε hε =>
      ⟨1, zero_le_one, fun X Y _ => by
        have h1 := hc Y [i] _ List.mem_cons_self
        beta_reduce
        rw [abs_of_nonneg (by positivity), one_mul, ← div_eq_mul_inv]
        exact (div_le_one_of_le₀ (by linarith) (by positivity)).trans (one_le_exp (by positivity))⟩
    have k1 := (ih hw' (half_pos hb)).mul_grow (.inl rfl) hone
    have k2 := (s2_kernel_sub hi (half_pos hb).le).mul_grow (.inl rfl)
      (s2Ray_grow w (half_pos hb)).grow
    intro ε h0 h1
    obtain ⟨C, hC, k1⟩ := k1 ε h0 h1
    obtain ⟨D, hD, k2⟩ := k2 ε h0 h1
    refine ⟨(C + D) / ε, by positivity, fun X Y hY => ?_⟩
    by_cases hz : ∀ j ∈ i :: w, j = 0
    · have h2 : MwordZeros (0 : ℝ) ((i :: w).map (s2Let (exp (-Y)))) := fun r hr => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
        simp [s2Let, hz j hj]
      beta_reduce
      rw [s2Ray_zeros hz, mword, mwordK_of_zeros h2, List.length_map, log_exp]
      simpa using by positivity
    have hlim : Tendsto (fun X => mword ((i :: w).map (s2Let (exp (-Y)))) (exp X) -
        s2Ray (X + 1 * Y) Y (i :: w)) atBot (𝓝 0) := by
      have word {u : List ℝ} (hu : ∀ r ∈ u, 0 ≤ r) (h : ¬MwordZeros 0 u) (c : ℝ) :
          Tendsto (fun X => mword u (exp (X + c))) atBot (𝓝 0) :=
        (mwordK_tendsto_zero one_pos (fun a ha => mwordGood_real (.inl (hu a ha))) h).comp
          (tendsto_exp_atBot_nhdsGT.comp (tendsto_atBot_add_const_right _ c tendsto_id))
      push Not at hz
      obtain ⟨j, hj, hj0⟩ := hz
      rw [← sub_zero (0 : ℝ)]
      refine Tendsto.sub ?_ ?_
      · refine (word (hc Y (i :: w)) (fun h => ?_) 0).congr fun X => by rw [add_zero]
        have h2 := h _ (List.mem_map_of_mem hj)
        have h3 := exp_pos (-Y)
        simp only [s2Let, hj0, ite_false] at h2
        split_ifs at h2
        · exact one_ne_zero h2
        · exact absurd h2 (by positivity)
      · refine mwordConv_rec (β := ℝ) (P := fun G => Tendsto G atBot (𝓝 0))
          (fun _ _ h h' => by simpa using h.add h') (F := fun X u => s2RayT (X + 1 * Y) u)
          (G := fun _ v => s2RayZ Y v) fun u v huv => ?_
        by_cases hv : ∀ i ∈ v, i = 0
        · by_cases hu : ∀ i ∈ u, i = 0 ∨ i = 4
          · simp only [s2RayT, ite_eq_left hu]
            have h5 := (word (s2_nonneg u 4) (fun h => ?_) (1 * Y)).mul_const (s2RayZ Y v)
            · rwa [zero_mul] at h5
            have hju : j ∈ u := (List.mem_append.1 (huv ▸ hj)).resolve_right fun h => hj0 (hv j h)
            simpa [(hu j hju).resolve_left hj0] using h _ (List.mem_map_of_mem hju)
          · simpa only [s2RayT, ite_eq_right hu, zero_mul] using tendsto_const_nhds
        · simpa only [s2RayZ, ite_eq_right hv, mul_zero] using tendsto_const_nhds
    have h3 := wexp_left_bound (A := (C + D) * exp (b * Y)) h0 (fun X =>
      (s2_mword_exp (hc Y (i :: w)) X).fun_sub ((s2Ray_cons hi w (X + 1 * Y) Y).comp_add_const X _))
      (fun X => ?_) hlim X
    · refine h3.trans (le_of_eq ?_)
      rw [one_mul, exp_add]
      ring
    · have e1 := k1 X Y hY
      have e2 := k2 X Y hY
      rw [show b / 2 + 0 = b / 2 by ring] at e1
      rw [add_halves] at e2
      have e3 : C * exp (1 * ε * X + b / 2 * Y) ≤ C * exp (1 * ε * X + b * Y) := by gcongr; linarith
      rw [show (C + D) * exp (b * Y) * exp (ε * X) = C * exp (1 * ε * X + b * Y) +
        D * exp (1 * ε * X + b * Y) by rw [exp_add, one_mul]; ring]
      refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (e1.trans e3) e2))
      congr 1
      ring

end QED.ThreeLoopE

end
