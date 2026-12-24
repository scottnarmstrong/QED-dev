/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordDeriv
public import QED.Polylog.MovingWordSmall
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regularized limits of words in moving letters by scale splitting

The letters are `0` or behave like `ℓ i * y ^ e i` as `y → 0⁺`. The regularized limit of the
value at infinity of a word is computed by cutting the word over the scales, the largest letters
first: in the segment of scale `p` a letter of exponent `p` becomes `ℓ i`, a smaller letter
becomes `0`, and a larger letter is not allowed.

For one scale, the path from `0` to infinity is followed over the window `[√y, 1 / y]`, where
the word is compared with a deconcatenation product.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology Polynomial
open QED.Polylog.HPL QED.ThreeLoopE

namespace QED.Polylog

variable {ι : Type*}

theorem mwordConv_map {β : Type*} (h : ι → β) (f g : List β → ℝ) (w : List ι) :
    mwordConv f g (w.map h) = mwordConv (fun u => f (u.map h)) (fun u => g (u.map h)) w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => simp only [List.map_cons, mwordConv, ih, List.map_nil]

/-- Letters `d i y` that are either of order one (`b i = true`, limit `k i`) or `O(y)`, with a
lower power bound, all with rate `O(y)`. -/
structure MwordSplit (d : ι → ℝ → ℝ) (k : ι → ℝ) (b : ι → Bool) (m M : ℝ) (N : ℕ)
    (S : List ι) : Prop where
  m_pos : 0 < m
  m_le : m ≤ 1
  M_le : 1 ≤ M
  N_pos : 1 ≤ N
  big : ∀ i ∈ S, b i = true → m ≤ k i
  small : ∀ i ∈ S, b i = false → k i = 0
  k_le : ∀ i ∈ S, k i ≤ M
  ev : ∀ᶠ y in 𝓝[>] 0, ∀ i ∈ S,
    (d i y = 0 ∨ m * y ^ N ≤ d i y) ∧ d i y ≤ M ∧ |d i y - k i| ≤ M * y

namespace MwordSplit

variable {d : ι → ℝ → ℝ} {k : ι → ℝ} {b : ι → Bool} {m M : ℝ} {N : ℕ} {S : List ι}

/-- The limit letters form a family of the same kind. -/
theorem const (h : MwordSplit d k b m M N S) : MwordSplit (fun i _ => k i) k b m M N S :=
  { h with
    ev := by
      filter_upwards [mword_eventually_unit] with y hy i hi
      have hM : 0 ≤ M := zero_le_one.trans h.M_le
      refine ⟨?_, h.k_le i hi, by simpa using mul_nonneg hM hy.1.le⟩
      cases hb : b i with
      | true =>
        refine Or.inr (le_trans ?_ (h.big i hi hb))
        exact mul_le_of_le_one_right h.m_pos.le (pow_le_one₀ hy.1.le hy.2.le)
      | false => exact Or.inl (h.small i hi hb) }

theorem mem (h : MwordSplit d k b m M N S) {w : List ι} (hw : ∀ i ∈ w, i ∈ S) :
    ∀ᶠ y in 𝓝[>] 0, y ∈ Ioo (0 : ℝ) 1 ∧ 0 < m * y ^ N ∧ m * y ^ N ≤ 1 ∧
      MwordIn (m * y ^ N) M (w.map (d · y)) := by
  filter_upwards [h.ev, mword_eventually_unit] with y h1 hy
  have hp := pow_pos hy.1 N
  refine ⟨hy, mul_pos h.m_pos hp, (mul_le_of_le_one_left hp.le h.m_le).trans
    (pow_le_one₀ hy.1.le hy.2.le),
    fun r hr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  exact (h1 i (hw i hi)).1.imp_right fun e => ⟨e, (h1 i (hw i hi)).2.1⟩

theorem power {y ε : ℝ} (hm : 0 < m) (hy : 0 < y) :
    (m * y ^ N) ^ (-(2 * ε)) = m ^ (-(2 * ε)) * y ^ (-(2 * ε * N)) := by
  rw [mul_rpow hm.le (pow_pos hy N).le, ← rpow_natCast, ← rpow_mul hy.le]
  ring_nf

/-- Words are slow in the window. -/
theorem slow (h : MwordSplit d k b m M N S) {w : List ι} (hw : ∀ i ∈ w, i ∈ S) :
    MwordSlow fun y x => mword (w.map (d · y)) x := by
  intro κ hκ
  set ε := min (1 / 4) (κ / (2 * N + 1)) with hε
  have hN : (0 : ℝ) < 2 * N + 1 := by positivity
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε * (2 * N + 1) ≤ κ := (le_div_iff₀ hN).1 (min_le_right _ _)
  obtain ⟨C, hC, hb⟩ := mwordK_bound (α := ℝ) w.length hε0 (min_le_left _ _) (le_refl (1 : ℝ))
  refine ⟨C * m ^ (-(2 * ε)) * 2, ?_⟩
  filter_upwards [h.mem hw] with y hy x hx
  obtain ⟨hy, h1, h2, h3⟩ := hy
  have hys : y ≤ √y := by
    rw [le_sqrt hy.1.le hy.1.le]; nlinarith [hy.1, hy.2]
  have hx0 : 0 < x := hy.1.trans_le (hys.trans hx.1)
  have hm := rpow_pos_of_pos h.m_pos (-(2 * ε))
  have e1 : x ^ ε ≤ y ^ (-ε) := by
    rw [rpow_neg hy.1.le, ← inv_rpow hy.1.le]
    exact rpow_le_rpow hx0.le hx.2 hε0.le
  have e2 : x ^ (-ε) ≤ y ^ (-ε) :=
    rpow_le_rpow_of_nonpos hy.1 (hys.trans hx.1) (by linarith)
  refine (hb mwordKernel 0 _ (by simp) _ x h1 h2 hx0 (h3.bound h1 x)).1.trans ?_
  rw [power h.m_pos hy.1]
  have e3 : y ^ (-(2 * ε * N)) * y ^ (-ε) ≤ y ^ (-κ) := by
    rw [← rpow_add hy.1]
    exact rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (by linarith)
  have p1 := rpow_pos_of_pos hy.1 (-(2 * ε * N))
  calc
    _ ≤ C * (m ^ (-(2 * ε)) * y ^ (-(2 * ε * N))) * (2 * y ^ (-ε)) := by gcongr; linarith
    _ = C * m ^ (-(2 * ε)) * 2 * (y ^ (-(2 * ε * N)) * y ^ (-ε)) := by ring
    _ ≤ _ := by gcongr

/-- The exponent used for the power bounds at the ends of the window. -/
theorem eps (N : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 32 ∧ 2 * ε * N ≤ 1 / 16 := by
  refine ⟨1 / (32 * (N + 1)), by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ N := by positivity
    linarith
  · rw [show 2 * (1 / (32 * ((N : ℝ) + 1))) * N = N / (16 * (N + 1)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- At the right end of the window a word is close to its expansion at infinity. -/
theorem right (h : MwordSplit d k b m M N S) {w : List ι} (hw : ∀ i ∈ w, i ∈ S) :
    MwordSmall fun y _ => mword (w.map (d · y)) y⁻¹ -
      (mwordAsym (w.map (d · y))).eval (log y⁻¹) := by
  obtain ⟨ε, h0, h1, h2⟩ := eps N
  obtain ⟨C, hC, hb⟩ := mwordAsym_bound w.length h0 (by linarith)
  have hM : 0 < M := zero_lt_one.trans_le h.M_le
  refine ⟨1 / 4, by norm_num, C * m ^ (-(2 * ε)) * M ^ (1 / 2 : ℝ) * 2, ?_⟩
  filter_upwards [h.mem hw, Ioo_mem_nhdsGT (inv_pos.2 hM)] with y hy hyM x _
  obtain ⟨hy, h3, h4, h5⟩ := hy
  have hy0 := hy.1
  have hm := rpow_pos_of_pos h.m_pos (-(2 * ε))
  refine (hb _ (by simp) _ M h3 h4 (h4.trans h.M_le) h5 y⁻¹
    ((le_inv_comm₀ hM hy0).2 hyM.2.le)).trans ?_
  rw [power h.m_pos hy0]
  have inv (a : ℝ) : y⁻¹ ^ (-a) = y ^ a := by rw [inv_rpow hy0.le, rpow_neg hy0.le, inv_inv]
  have key (a : ℝ) (ha : 5 / 16 ≤ a) : y ^ (-(2 * ε * N)) * y ^ a ≤ y ^ (1 / 4 : ℝ) := by
    rw [← rpow_add hy0]
    exact rpow_le_rpow_of_exponent_ge hy0 hy.2.le (by linarith)
  rw [inv, inv]
  calc
    _ = C * m ^ (-(2 * ε)) * M ^ (1 / 2 : ℝ) * (y ^ (-(2 * ε * N)) * y ^ (1 / 2 - ε) +
      y ^ (-(2 * ε * N)) * y ^ (1 / 2 + ε)) := by ring
    _ ≤ C * m ^ (-(2 * ε)) * M ^ (1 / 2 : ℝ) * (y ^ (1 / 4 : ℝ) + y ^ (1 / 4 : ℝ)) := by
      gcongr
      · exact key _ (by linarith)
      · exact key _ (by linarith)
    _ = _ := by ring

/-- At the left end a word in small letters is close to its expansion at infinity. -/
theorem left_small (h : MwordSplit d k b m M N S) {w : List ι} (hw : ∀ i ∈ w, i ∈ S)
    (hb : ∀ i ∈ w, b i = false) :
    MwordSmall fun y _ => mword (w.map (d · y)) √y -
      (mwordAsym (w.map (d · y))).eval (log √y) := by
  obtain ⟨ε, h0, h1, h2⟩ := eps N
  obtain ⟨C, hC, hbd⟩ := mwordAsym_bound w.length h0 (by linarith)
  have hM : 0 < M := zero_lt_one.trans_le h.M_le
  refine ⟨1 / 16, by norm_num, C * m ^ (-(2 * ε)) * M ^ (1 / 2 : ℝ) * 2, ?_⟩
  filter_upwards [h.mem hw, h.ev, Ioo_mem_nhdsGT (show 0 < (M ^ 2)⁻¹ by positivity)]
    with y hy hev hyM x _
  obtain ⟨hy, h3, h4, h5⟩ := hy
  have hy0 := hy.1
  have hm := rpow_pos_of_pos h.m_pos (-(2 * ε))
  have hs : M * y ≤ √y := by
    rw [le_sqrt (by positivity) hy0.le]
    have : y * M ^ 2 < 1 := by
      have := hyM.2
      rwa [← one_div, lt_div_iff₀ (by positivity)] at this
    nlinarith
  have hμ : m * y ^ N ≤ M * y := by
    have e1 : y ^ N ≤ y := by
      simpa using pow_le_pow_of_le_one hy0.le hy.2.le h.N_pos
    exact mul_le_mul (h.m_le.trans h.M_le) e1 (by positivity) hM.le
  have hin : MwordIn (m * y ^ N) (M * y) (w.map (d · y)) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    refine (hev i (hw i hi)).1.imp_right fun e => ⟨e, ?_⟩
    have := (hev i (hw i hi)).2.2
    rw [h.small i (hw i hi) (hb i hi), sub_zero] at this
    exact (le_abs_self _).trans this
  refine (hbd _ (by simp) _ (M * y) h3 h4 hμ hin √y hs).trans ?_
  have sq (a : ℝ) : √y ^ (-a) = y ^ (-(a / 2)) := by
    rw [sqrt_eq_rpow, ← rpow_mul hy0.le]; ring_nf
  have key (a : ℝ) (ha : a ≤ 17 / 32) :
      y ^ (-(2 * ε * N)) * y ^ (1 / 2 : ℝ) * y ^ (-(a / 2)) ≤ y ^ (1 / 16 : ℝ) := by
    rw [← rpow_add hy0, ← rpow_add hy0]
    exact rpow_le_rpow_of_exponent_ge hy0 hy.2.le (by linarith)
  rw [power h.m_pos hy0, sq, sq, mul_rpow hM.le hy0.le]
  calc
    _ = C * m ^ (-(2 * ε)) * M ^ (1 / 2 : ℝ) *
      (y ^ (-(2 * ε * N)) * y ^ (1 / 2 : ℝ) * y ^ (-((1 / 2 - ε) / 2)) +
        y ^ (-(2 * ε * N)) * y ^ (1 / 2 : ℝ) * y ^ (-((1 / 2 + ε) / 2))) := by ring
    _ ≤ C * m ^ (-(2 * ε)) * M ^ (1 / 2 : ℝ) * (y ^ (1 / 16 : ℝ) + y ^ (1 / 16 : ℝ)) := by
      gcongr
      · exact key _ (by linarith)
      · exact key _ (by linarith)
    _ = _ := by ring

/-- At the left end a word with a letter of order one is small. -/
theorem left_big (h : MwordSplit d k b m M N S) {w : List ι} (hw : ∀ i ∈ w, i ∈ S)
    (hb : ∃ i ∈ w, b i = true) : MwordSmall fun y _ => mword (w.map (d · y)) √y := by
  obtain ⟨ε, h0, h1, h2⟩ := eps N
  obtain ⟨C, hC, hbd⟩ := mword_big_bound w.length h0 (by linarith) (half_pos h.m_pos)
  have hM : 0 < M := zero_lt_one.trans_le h.M_le
  have hmp := h.m_pos
  refine ⟨1 / 16, by norm_num, C * m ^ (-(2 * ε)), ?_⟩
  filter_upwards [h.mem hw, h.ev, Ioo_mem_nhdsGT (show 0 < m / 2 / M by positivity)]
    with y hy hev hyM x _
  obtain ⟨hy, h3, h4, h5⟩ := hy
  have hy0 := hy.1
  have hm := rpow_pos_of_pos h.m_pos (-(2 * ε))
  obtain ⟨i, hi, hbi⟩ := hb
  have hbig : m / 2 ≤ d i y := by
    have e1 := (hev i (hw i hi)).2.2
    have e2 := h.big i (hw i hi) hbi
    have e3 : y * M < m / 2 := (lt_div_iff₀ hM).1 hyM.2
    linarith [(abs_le.1 e1).1]
  refine (hbd _ (by simp) _ h3 h4 (fun r hr => (h5 r hr).imp_right (·.1))
    ⟨_, List.mem_map_of_mem hi, hbig⟩ √y ⟨sqrt_pos.2 hy0, sqrt_le_one.2 hy.2.le⟩).trans ?_
  rw [power h.m_pos hy0, sqrt_eq_rpow, ← rpow_mul hy0.le]
  calc
    _ = C * m ^ (-(2 * ε)) * (y ^ (-(2 * ε * N)) * y ^ (1 / 2 * (1 / 4) : ℝ)) := by ring
    _ ≤ _ := by
      gcongr
      rw [← rpow_add hy0]
      exact rpow_le_rpow_of_exponent_ge hy0 hy.2.le (by linarith)

/-- Value at infinity of a word in small letters, and `0` for the other words. -/
noncomputable def tail (d : ι → ℝ → ℝ) (b : ι → Bool) (y : ℝ) (v : List ι) : ℝ :=
  if ∀ i ∈ v, b i = false then mwordInf (v.map (d · y)) else 0

variable (h : MwordSplit d k b m M N S)
  (hV : ∀ v : List ι, (∀ i ∈ v, i ∈ S) → (∀ i ∈ v, b i = false) →
    MwordSlow fun y _ => mwordInf (v.map (d · y)))

include hV in
theorem tail_slow {v : List ι} (hv : ∀ i ∈ v, i ∈ S) : MwordSlow fun y _ => tail d b y v := by
  by_cases hb : ∀ i ∈ v, b i = false
  · simpa only [tail, ite_eq_left hb] using hV v hv hb
  · simpa only [tail, ite_eq_right hb] using mwordSlow_const 0

include h hV

/-- Comparison with the deconcatenation product at the left end of the window. -/
theorem compare_left {w : List ι} (hw : ∀ i ∈ w, i ∈ S) :
    MwordSmall fun y _ => mword (w.map (d · y)) √y -
      mwordConv (fun u => mword (u.map k) √y) (tail d b y) w := by
  by_cases hb : ∀ i ∈ w, b i = false
  · refine (h.left_small hw hb).congr (Eventually.of_forall fun y x _ => ?_)
    rw [mwordAsym_eval_conv, mwordConv_map]
    congr 1
    refine mwordConv_congr fun u v huv => ?_
    have hu : ∀ i ∈ u, i ∈ w := fun i hi => huv ▸ List.mem_append_left _ hi
    have hv : ∀ i ∈ v, i ∈ w := fun i hi => huv ▸ List.mem_append_right _ hi
    have hz : MwordZeros 0 (u.map k) := fun r hr => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      exact h.small i (hw i (hu i hi)) (hb i (hu i hi))
    rw [mword, mwordK_of_zeros hz, tail, ite_eq_left fun i hi => hb i (hv i hi)]
    simp only [List.length_map]
  · push Not at hb
    obtain ⟨i, hi, hbi⟩ := hb
    have hbi : b i = true := by simpa using hbi
    refine (h.left_big hw ⟨i, hi, hbi⟩).sub ?_
    refine mwordConv_rec (β := ℝ) (P := fun F => MwordSmall fun y _ => F y)
      (fun F G hF hG => hF.add hG) (F := fun y u => mword (u.map k) √y)
      (G := fun y => tail d b y) fun u v huv => ?_
    have hu : ∀ i ∈ u, i ∈ S := fun i hi => hw i (huv ▸ List.mem_append_left _ hi)
    have hv : ∀ i ∈ v, i ∈ S := fun i hi => hw i (huv ▸ List.mem_append_right _ hi)
    by_cases hbv : ∀ i ∈ v, b i = false
    · have hiu : i ∈ u := by
        rw [← huv] at hi
        refine (List.mem_append.1 hi).resolve_right fun hiv => ?_
        simp [hbv i hiv] at hbi
      exact (h.const.left_big hu ⟨i, hiu, hbi⟩).mul_slow (tail_slow hV hv)
    · simpa only [tail, ite_eq_right hbv, mul_zero] using mwordSmall_zero

/-- Comparison with the deconcatenation product in the whole window. -/
theorem compare {w : List ι} (hw : ∀ i ∈ w, i ∈ S) :
    MwordSmall fun y x => mword (w.map (d · y)) x -
      mwordConv (fun u => mword (u.map k) x) (tail d b y) w := by
  induction w with
  | nil => simpa [mwordConv, tail] using mwordSmall_zero
  | cons a w ih =>
    have hw' : ∀ i ∈ w, i ∈ S := fun i hi => hw i (List.mem_cons_of_mem _ hi)
    have ha := hw a List.mem_cons_self
    have hM : 0 < M := zero_lt_one.trans_le h.M_le
    have hk : 0 ≤ k a := by
      cases hb : b a with
      | true => exact h.m_pos.le.trans (h.big a ha hb)
      | false => exact (h.small a ha hb).ge
    have hknn {u : List ι} (hu : ∀ i ∈ u, i ∈ S) : ∀ r ∈ u.map k, 0 ≤ r := fun r hr => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      cases hb : b i with
      | true => exact h.m_pos.le.trans (h.big i (hu i hi) hb)
      | false => exact (h.small i (hu i hi) hb).ge
    refine MwordSmall.of_deriv (h.compare_left hV hw)
      (F' := fun y x => (x + d a y)⁻¹ * mword (w.map (d · y)) x -
        (x + k a)⁻¹ * mwordConv (fun u => mword (u.map k) x) (tail d b y) w) ?_ ?_
    · filter_upwards [h.mem hw] with y hy x hx
      obtain ⟨hy, h3, h4, h5⟩ := hy
      have hx0 : 0 < x := (sqrt_pos.2 hy.1).trans_le hx.1
      refine (mword_hasDerivAt (h5.nonneg h3) hx0).sub ?_
      have := mwordConv_hasDerivAt (g := tail d b y) (w := w) (x := x)
        (F := fun x u => mword ((a :: u).map k) x)
        (F' := fun u => (x + k a)⁻¹ * mword (u.map k) x) fun u v huv =>
          mword_hasDerivAt (hknn fun i hi => (List.mem_cons.1 hi).elim (fun e => e ▸ ha)
            fun hi => hw' i (huv ▸ List.mem_append_left _ hi)) hx0
      rw [mwordConv_mul] at this
      refine (this.const_add (tail d b y (a :: w))).congr_of_eventuallyEq
        (Eventually.of_forall fun x => ?_)
      simp [mwordConv]
    · have h1 : MwordSmall fun y x => x * ((x + d a y)⁻¹ - (x + k a)⁻¹) := by
        refine ⟨1 / 2, by norm_num, M, ?_⟩
        filter_upwards [h.mem hw, h.ev] with y hy hev x hx
        obtain ⟨hy, h3, h4, h5⟩ := hy
        have hs := sqrt_pos.2 hy.1
        have hx0 : 0 < x := hs.trans_le hx.1
        have hd : 0 ≤ d a y := h5.nonneg h3 _ (by simp)
        have e1 := (hev a ha).2.2
        have e2 : x * ((x + d a y)⁻¹ - (x + k a)⁻¹) =
            -(d a y - k a) * (x / ((x + d a y) * (x + k a))) := by
          field_simp
          ring
        have e3 : x / ((x + d a y) * (x + k a)) ≤ (√y)⁻¹ := by
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hs]
          nlinarith [mul_nonneg hd hk, mul_nonneg hx0.le hd, mul_nonneg hx0.le hk,
            mul_le_mul_of_nonneg_left hx.1 hx0.le]
        rw [e2, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ x / _), ← sqrt_eq_rpow]
        calc
          _ ≤ M * y * (√y)⁻¹ := mul_le_mul e1 e3 (by positivity)
            (mul_nonneg hM.le hy.1.le)
          _ = M * √y := by
            nth_rewrite 1 [← mul_self_sqrt hy.1.le]
            field_simp
      have h2 : MwordSmall fun y x => x * (x + k a)⁻¹ * (mword (w.map (d · y)) x -
          mwordConv (fun u => mword (u.map k) x) (tail d b y) w) := by
        refine (ih hw').of_le ?_
        filter_upwards [mword_eventually_unit] with y hy x hx
        have hx0 : 0 < x := (sqrt_pos.2 hy.1).trans_le hx.1
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x * (x + k a)⁻¹)]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
      exact ((h1.mul_slow (h.slow hw')).add h2).congr
        (Eventually.of_forall fun _ _ _ => by ring)

/-- The same comparison for the expansions at infinity. -/
theorem compare_asym {w : List ι} (hw : ∀ i ∈ w, i ∈ S) :
    MwordSmall fun y x => (mwordAsym (w.map (d · y))).eval (log x) -
      mwordConv (fun u => (mwordAsym (u.map k)).eval (log x)) (tail d b y) w := by
  have hright (w : List ι) (hw : ∀ i ∈ w, i ∈ S) :
      MwordSmall fun y _ => (mwordAsym (w.map (d · y))).eval (log y⁻¹) -
        mwordConv (fun u => (mwordAsym (u.map k)).eval (log y⁻¹)) (tail d b y) w := by
    have h1 := (h.compare hV hw).at_right
    have h2 := h.right hw
    have h3 : MwordSmall fun y _ =>
        mwordConv (fun u => mword (u.map k) y⁻¹ - (mwordAsym (u.map k)).eval (log y⁻¹))
          (tail d b y) w := by
      refine mwordConv_rec (β := ℝ) (P := fun F => MwordSmall fun y _ => F y)
        (fun F G hF hG => hF.add hG)
        (F := fun y u => mword (u.map k) y⁻¹ - (mwordAsym (u.map k)).eval (log y⁻¹))
        (G := fun y => tail d b y) fun u v huv => ?_
      exact (h.const.right fun i hi => hw i (huv ▸ List.mem_append_left _ hi)).mul_slow
        (tail_slow hV fun i hi => hw i (huv ▸ List.mem_append_right _ hi))
    refine ((h1.sub h2).add h3).congr (Eventually.of_forall fun y x _ => ?_)
    have e (f f' g : List ι → ℝ) (w : List ι) : mwordConv (fun u => f u - f' u) g w =
        mwordConv f g w - mwordConv f' g w := by
      induction w generalizing f f' with
      | nil => simp only [mwordConv]; ring
      | cons a w ih => simp only [mwordConv, ih]; ring
    rw [e]
    ring
  induction w with
  | nil => simpa [mwordConv, tail, mwordAsym] using mwordSmall_zero
  | cons a w ih =>
    have hw' : ∀ i ∈ w, i ∈ S := fun i hi => hw i (List.mem_cons_of_mem _ hi)
    set F : ℝ → ℝ → ℝ := fun y x => (mwordAsym ((a :: w).map (d · y))).eval (log x) -
      mwordConv (fun u => (mwordAsym (u.map k)).eval (log x)) (tail d b y) (a :: w) with hF
    have hasym (c : ℝ) (u : List ℝ) {x : ℝ} (hx : 0 < x) :
        HasDerivAt (fun x => (mwordAsym (c :: u)).eval (log x))
          (x⁻¹ * (mwordAsym u).eval (log x)) x := by
      have := ((mwordAsym (c :: u)).hasDerivAt (log x)).comp x (hasDerivAt_log hx.ne')
      rwa [mwordAsym, derivative_add, derivative_C, zero_add, mwordPrim_derivative,
        mul_comm] at this
    have h1 : MwordSmall fun y x => F y x - F y √y := by
      refine MwordSmall.of_deriv (by simpa using mwordSmall_zero)
        (F' := fun y x => x⁻¹ * ((mwordAsym (w.map (d · y))).eval (log x) -
          mwordConv (fun u => (mwordAsym (u.map k)).eval (log x)) (tail d b y) w)) ?_ ?_
      · filter_upwards [mword_eventually_unit] with y hy x hx
        have hx0 : 0 < x := (sqrt_pos.2 hy.1).trans_le hx.1
        refine HasDerivAt.sub_const _ ?_
        have := mwordConv_hasDerivAt (g := tail d b y) (w := w) (x := x)
          (F := fun x u => (mwordAsym ((a :: u).map k)).eval (log x))
          (F' := fun u => x⁻¹ * (mwordAsym (u.map k)).eval (log x)) fun u v _ => hasym _ _ hx0
        rw [mwordConv_mul] at this
        refine (((hasym (d a y) (w.map (d · y)) hx0).sub
          (this.const_add (tail d b y (a :: w)))).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => ?_)
        simp [hF, mwordConv, mwordAsym]
      · refine (ih hw').congr ?_
        filter_upwards [mword_eventually_unit] with y hy x hx
        have hx0 : 0 < x := (sqrt_pos.2 hy.1).trans_le hx.1
        rw [← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]
    have h2 : MwordSmall fun y _ => F y √y :=
      ((hright (a :: w) hw).sub h1.at_right).congr (Eventually.of_forall fun y x _ => by
        simp only [hF]; ring)
    exact (h1.add h2).congr (Eventually.of_forall fun _ _ _ => by ring)

/-- **One step of scale splitting.** -/
theorem inf_small {w : List ι} (hw : ∀ i ∈ w, i ∈ S) :
    MwordSmall fun y _ => mwordInf (w.map (d · y)) -
      mwordConv (fun u => mwordInf (u.map k)) (tail d b y) w := by
  obtain ⟨δ, hδ, C, hC⟩ := h.compare_asym hV hw
  refine ⟨δ, hδ, C, ?_⟩
  filter_upwards [hC, mword_eventually_unit] with y h1 hy x _
  have := h1 1 ⟨sqrt_le_one.2 hy.2.le, (one_le_inv₀ hy.1).2 hy.2.le⟩
  simpa only [log_one, ← coeff_zero_eq_eval_zero, mwordInf] using this

end MwordSplit

end QED.Polylog

end
