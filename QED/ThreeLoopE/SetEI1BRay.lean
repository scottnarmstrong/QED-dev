/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BTabRays
public import QED.ThreeLoopE.SetEI1H6Tools
import QED.Polylog.MovingWordEdge

/-!
# The limit of a table on a ray

A table of words in `s` and in `g`, `i1TabSum`, along `s = x * exp (ς * Y)` for `Y → ∞`. The letters
of the words in `s` are `exp (ς * Y) * d i (exp (-Y))`, where `d i` has a positive limit `ρ i` or
grows at least like `exp Y`. A word that contains a letter of the second kind is negligible.

* `RayLetters`: the assumptions on the letters.
* `RayLetters.word`: the limit of a word in `s`.
* `s2Eq_comp`: a function with a logarithmic expansion at a moving point.
* `RayLetters.table`: the limit of a table.
-/

@[expose] public section

open Set Real Filter Topology QED.Polylog Polynomial

namespace QED.ThreeLoopE

/-- Letters for a ray: `d 0 = 0`; `d i y → ρ i > 0` with the rate `O(y)`; or, if `big i`,
`d i y ≥ κ / y` with `κ > 0`. -/
structure RayLetters (d : ℕ → ℝ → ℝ) (big : ℕ → Bool) (ρ : ℕ → ℝ) : Prop where
  zero : ∀ y, d 0 y = 0
  rho_zero : ρ 0 = 0
  big_zero : big 0 = false
  nonneg : ∀ i y, 0 < y → 0 ≤ d i y
  small : ∀ i, i ≠ 0 → big i = false → 0 < ρ i ∧ ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0, |d i y - ρ i| ≤ C * y
  large : ∀ i, big i = true → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ y in 𝓝[>] 0, κ / y ≤ d i y

namespace RayLetters

variable {d : ℕ → ℝ → ℝ} {big : ℕ → Bool} {ρ : ℕ → ℝ} {x : ℝ}

/-- A common lower bound. -/
theorem lower (h : RayLetters d big ρ) (w : List ℕ) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
    ∀ᶠ y in 𝓝[>] 0, ∀ i ∈ w, i ≠ 0 → (if big i then κ / y else κ) ≤ d i y := by
  induction w with
  | nil => exact ⟨1, one_pos, le_rfl, by simp⟩
  | cons a w ih =>
    obtain ⟨κ, h1, h2, h3⟩ := ih
    obtain ⟨η, h4, h5⟩ : ∃ η : ℝ, 0 < η ∧
        ∀ᶠ y in 𝓝[>] 0, a ≠ 0 → (if big a then η / y else η) ≤ d a y := by
      rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨1, one_pos, by simp⟩
      · cases hb : big a with
        | true =>
          obtain ⟨η, h4, h5⟩ := h.large a hb
          exact ⟨η, h4, h5.mono fun y hy _ => by simpa using hy⟩
        | false =>
          obtain ⟨h4, C, h5⟩ := h.small a ha hb
          refine ⟨ρ a / 2, half_pos h4, ?_⟩
          have h6 : Tendsto (fun y : ℝ => C * y) (𝓝[>] 0) (𝓝 0) := by
            have : Tendsto (fun y : ℝ => C * y) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
            rw [mul_zero] at this
            exact this.mono_left nhdsWithin_le_nhds
          filter_upwards [h5, h6.eventually_lt_const (half_pos h4)] with y h7 h8 _
          have := (abs_le.1 h7).1
          simp only [Bool.false_eq_true, ite_false]
          linarith
    refine ⟨min κ η, lt_min h1 h4, (min_le_left _ _).trans h2, ?_⟩
    filter_upwards [h3, h5, self_mem_nhdsWithin] with y h3 h5 hy i hi h0
    have hy : 0 < y := hy
    have m {θ : ℝ} (hθ : min κ η ≤ θ) : (if big i then min κ η / y else min κ η) ≤
        if big i then θ / y else θ := by
      split_ifs
      · exact div_le_div_of_nonneg_right hθ hy.le
      · exact hθ
    rcases List.mem_cons.1 hi with rfl | hi
    · exact (m (min_le_right _ _)).trans (h5 h0)
    · exact (m (min_le_left _ _)).trans (h3 i hi h0)

/-- **A word with a large letter is negligible.** -/
theorem word_large (h : RayLetters d big ρ) {w : List ℕ} (hw : ∃ i ∈ w, big i = true)
    (hx : 0 < x) : S2Eq (fun Y => mword (w.map (d · (exp (-Y)))) x) fun _ => 0 := by
  obtain ⟨κ, hκ, hκ1, hl⟩ := h.lower w
  obtain ⟨C, hC, hb⟩ := mwordK_bound (α := ℕ) w.length (ε := 1 / 4) (κ := max 1 x / κ)
    (by norm_num) le_rfl ((one_le_div hκ).2 (hκ1.trans (le_max_left _ _)))
  refine h6_eq_of_ev (C := C * 1 ^ (-(2 * (1 / 4)) : ℝ) * x ^ (1 / 4 : ℝ)) (δ := 1) one_pos ?_
  filter_upwards [hl, Ioc_mem_nhdsGT one_pos] with y hl hy
  have hy0 := hy.1
  have hyi : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).2 hy.2
  have hz : ¬∀ i ∈ w, i = 0 := fun hz => by
    obtain ⟨i, hi, hi1⟩ := hw
    rw [hz i hi, h.big_zero] at hi1
    simp at hi1
  have hpos : ∀ i ∈ w, i ≠ 0 → 0 < d i y := fun i hi h0 => by
    refine lt_of_lt_of_le ?_ (hl i hi h0)
    split_ifs <;> positivity
  set l : ℕ → ℝ := fun i => if big i then y⁻¹ else 1 with hldef
  have hl0 : l 0 = 1 := by simp [hldef, h.big_zero]
  have h1 := mwordK_scale (K := fun i t => (t + d i y)⁻¹) (o := 0) (l := l) hl0 w x
  rw [mwordK_eq_mword (c := (d · y)) (fun i hi => ⟨fun h' => h' ▸ h.zero y, fun h' => by
    by_contra h0
    exact (hpos i hi h0).ne' h'⟩) (fun _ _ _ => rfl)] at h1
  have h2 := (hb (fun i t => l i * (t + d i y)⁻¹) 0 w rfl 1 x one_pos le_rfl hx fun i hi =>
    ⟨fun h0 t => by simp [h0, hl0, h.zero], fun h0 t ht => ?_⟩).2.1 hz
  · rw [h1, abs_mul] at h2
    have h3 : y⁻¹ ≤ (w.map l).prod := by
      have h1l (i : ℕ) : 1 ≤ l i := by simp only [hldef]; split_ifs <;> linarith
      obtain ⟨i, hi, hi1⟩ := hw
      have : l i ≤ (w.map l).prod := (list_le_prod (by simpa using fun a _ => h1l a)).2 _
        (List.mem_map_of_mem hi)
      simpa [hldef, hi1] using this
    rw [abs_of_pos ((inv_pos.2 hy0).trans_le h3)] at h2
    rw [neg_neg, exp_log hy0, sub_zero, rpow_one, ← div_le_iff₀ hy0, div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans h2
  · have h4 := hl i hi h0
    have h5 : 0 < t + d i y := add_pos ht.1 (hpos i hi h0)
    have h6 : l i * (t + d i y)⁻¹ ≤ κ⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ h5]
      simp only [hldef]
      have h7 : 0 ≤ κ⁻¹ * t := mul_nonneg (inv_pos.2 hκ).le ht.1.le
      split_ifs at h4 ⊢ with hi1
      · have h8 : κ⁻¹ * (κ / y) ≤ κ⁻¹ * d i y := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hκ).le
        rw [show κ⁻¹ * (κ / y) = y⁻¹ by field_simp] at h8
        linarith
      · have h8 : κ⁻¹ * κ ≤ κ⁻¹ * d i y := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hκ).le
        rw [inv_mul_cancel₀ hκ.ne'] at h8
        linarith
    have h7 : 0 < l i * (t + d i y)⁻¹ := by
      simp only [hldef]; split_ifs <;> positivity
    have h8 : 1 ≤ max 1 x * min 1⁻¹ t⁻¹ := by
      have hm : (0 : ℝ) < max 1 x := lt_max_of_lt_left one_pos
      rcases min_choice (1 : ℝ)⁻¹ t⁻¹ with h | h <;> rw [h]
      · simp
      · rw [← div_eq_mul_inv, le_div_iff₀ ht.1, one_mul]
        exact ht.2.trans (le_max_right _ _)
    rw [abs_of_pos h7, div_mul_eq_mul_div, le_div_iff₀ hκ]
    have h9 := mul_le_mul_of_nonneg_right h6 hκ.le
    rw [inv_mul_cancel₀ hκ.ne'] at h9
    exact h9.trans h8

/-- The limit of a word in `s`: the word at `x` in the limit letters, the powers of `Z` for the
zeros at its end; zero if there is a large letter. -/
noncomputable def lim (big : ℕ → Bool) (ρ : ℕ → ℝ) (x Z : ℝ) (w : List ℕ) : ℝ :=
  if ∀ i ∈ w, big i = false then
    mwordConv (fun u => mword (u.map ρ) x) (fun v => h6Pow Z (v.map ρ)) w else 0

theorem rho_eq_zero (h : RayLetters d big ρ) {i : ℕ} (hi : big i = false) : ρ i = 0 ↔ i = 0 :=
  ⟨fun h0 => by_contra fun h1 => (h.small i h1 hi).1.ne' h0, fun h0 => h0 ▸ h.rho_zero⟩

/-- Deconcatenation products; the assumptions only for the parts of the word. -/
theorem conv_of_parts {F F' G G' : ℝ → List ℕ → ℝ} {w : List ℕ}
    (H : ∀ u v, u ++ v = w → S2Eq (fun Y => F Y u) (fun Y => F' Y u) ∧
      S2Eq (fun Y => G Y v) fun Y => G' Y v) :
    S2Eq (fun Y => mwordConv (F Y) (G Y) w) fun Y => mwordConv (F' Y) (G' Y) w := by
  induction w generalizing F F' with
  | nil => exact (H [] [] rfl).1.mul (H [] [] rfl).2
  | cons a w ih =>
    exact ((H [] _ rfl).1.mul (H [] _ rfl).2).add
      (ih fun u v huv => ⟨(H (a :: u) v (by simp [huv])).1, (H (a :: u) v (by simp [huv])).2⟩)

theorem pow_self (ς : ℝ) (v : List ℝ) :
    S2Eq (fun Y => h6Pow (ς * Y) v) fun Y => h6Pow (ς * Y) v := by
  refine S2Eq.of_le (C := 0) one_pos ?_ fun Y _ => by simp
  unfold h6Pow
  split_ifs
  · exact ⟨(C ς * X) ^ v.length * C ((v.length.factorial : ℝ))⁻¹, fun Y => by
      simp [div_eq_mul_inv]⟩
  · exact ⟨0, by simp⟩

/-- The powers of the logarithm, for the moving letters. -/
theorem pow (h : RayLetters d big ρ) (ς : ℝ) (v : List ℕ) :
    S2Eq (fun Y => h6Pow (ς * Y) (v.map (d · (exp (-Y))))) fun Y =>
      if ∀ i ∈ v, big i = false then h6Pow (ς * Y) (v.map ρ) else 0 := by
  by_cases hz : ∀ i ∈ v, i = 0
  · have hb : ∀ i ∈ v, big i = false := fun i hi => hz i hi ▸ h.big_zero
    simp only [ite_eq_left hb]
    refine (pow_self ς (v.map ρ)).congr (fun Y _ => ?_) fun _ => rfl
    congr 1
    exact List.map_congr_left fun i hi => by rw [hz i hi, h.zero, h.rho_zero]
  · obtain ⟨κ, hκ, -, hl⟩ := h.lower v
    have e : (fun Y : ℝ => if ∀ i ∈ v, big i = false then h6Pow (ς * Y) (v.map ρ) else 0) =
        fun _ => 0 := by
      funext Y
      split_ifs with hb
      · refine ite_eq_right fun h0 => hz fun i hi => ?_
        exact (h.rho_eq_zero (hb i hi)).1 (h0 _ (List.mem_map_of_mem hi))
      · rfl
    rw [e]
    refine h6_eq_of_ev (C := 0) one_pos ?_
    filter_upwards [hl, self_mem_nhdsWithin] with y hl hy
    have hy : 0 < y := hy
    push Not at hz
    obtain ⟨i, hi, hi0⟩ := hz
    have h1 : 0 < d i y := by
      refine lt_of_lt_of_le ?_ (hl i hi hi0)
      split_ifs <;> positivity
    rw [neg_neg, exp_log hy, h6Pow, ite_eq_right fun h0 => h1.ne' (h0 _ (List.mem_map_of_mem
      (f := (d · y)) hi))]
    simp

/-- **The limit of a word in `s`.** -/
theorem word (h : RayLetters d big ρ) (ς : ℝ) (hx : 0 < x) (w : List ℕ) :
    S2Eq (fun Y => mword (w.map fun i => exp (ς * Y) * d i (exp (-Y))) (exp (ς * Y) * x))
      fun Y => lim big ρ x (ς * Y) w := by
  have hs (Y : ℝ) : mword (w.map fun i => exp (ς * Y) * d i (exp (-Y))) (exp (ς * Y) * x) =
      mwordConv (fun u => mword (u.map (d · (exp (-Y)))) x)
        (fun v => h6Pow (ς * Y) (v.map (d · (exp (-Y))))) w := by
    have h0 : ∀ r ∈ w.map (d · (exp (-Y))), 0 ≤ r :=
      List.forall_mem_map.2 fun i _ => h.nonneg i _ (exp_pos _)
    have := h6_scale (exp_pos (ς * Y)) h0 hx
    rw [log_exp, mwordConv_map, List.map_map] at this
    exact this
  refine (conv_of_parts (w := w) (F := fun Y u => mword (u.map (d · (exp (-Y)))) x)
    (F' := fun _ u => if ∀ i ∈ u, big i = false then mword (u.map ρ) x else 0)
    (G := fun Y v => h6Pow (ς * Y) (v.map (d · (exp (-Y)))))
    (G' := fun Y v => if ∀ i ∈ v, big i = false then h6Pow (ς * Y) (v.map ρ) else 0)
    fun u v _ => ⟨?_, h.pow ς v⟩).congr (fun Y _ => (hs Y).symm) fun Y => ?_
  · by_cases hb : ∀ i ∈ u, big i = false
    · simp only [ite_eq_left hb]
      refine h6_letters (fun i hi => ?_) hx
      rcases eq_or_ne i 0 with rfl | h0
      · exact .inl ⟨h.zero, h.rho_zero⟩
      · exact .inr (h.small i h0 (hb i hi))
    · simp only [ite_eq_right hb]
      push Not at hb
      obtain ⟨i, hi, hb⟩ := hb
      exact h.word_large ⟨i, hi, by simpa using hb⟩ hx
  · unfold lim
    split_ifs with hw
    · refine mwordConv_congr fun u v huv => ?_
      rw [ite_eq_left fun i hi => hw i (huv ▸ List.mem_append_left _ hi),
        ite_eq_left fun i hi => hw i (huv ▸ List.mem_append_right _ hi)]
    · rw [mwordConv_congr (f' := fun _ => 0) (g' := fun _ => 0) fun u v huv => ?_]
      · clear * -
        induction w with
        | nil => simp [mwordConv]
        | cons a w ih => simp [mwordConv, ih]
      · rw [mul_zero, mul_eq_zero]
        by_contra h0
        push Not at h0
        refine hw fun i hi => ?_
        rw [← huv, List.mem_append] at hi
        rcases hi with hi | hi
        · exact (by_contra fun h1 => h0.1 (ite_eq_right h1) :
            ∀ i ∈ u, big i = false) i hi
        · exact (by_contra fun h1 => h0.2 (ite_eq_right h1) :
            ∀ i ∈ v, big i = false) i hi

end RayLetters

/-! ### Words in `g` -/

/-- A polynomial of a function with a polynomial limit. -/
theorem _root_.QED.ThreeLoopE.S2Eq.poly {f f' : ℝ → ℝ} (h : S2Eq f f') (P : ℝ[X]) :
    S2Eq (fun Y => P.eval (f Y)) fun Y => P.eval (f' Y) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    refine (S2Eq.const a).mul ?_
    induction n with
    | zero => simpa using S2Eq.const 1
    | succ n ih => simpa [pow_succ] using ih.mul h

/-- **A function with a logarithmic expansion at a moving point** `γ Y`, with
`log (γ Y) = a * Y + b` up to an exponentially small error. -/
theorem s2Eq_comp {F γ : ℝ → ℝ} {l : Filter ℝ} {P : ℝ[X]} (hF : I4OuterLogExpansion l F P)
    {a b : ℝ} (ha : a ≠ 0) (h : ReparNear (fun Y => log (γ Y)) (C a * X + C b))
    (hl : Tendsto γ atTop l) : S2Eq (fun Y => F (γ Y)) fun Y => P.eval (a * Y + b) := by
  obtain ⟨ε, A, hε, hA, h1⟩ := h
  simp only [eval_add, eval_mul, eval_C, eval_X] at h1
  have h2 : S2Eq (fun Y => log (γ Y)) fun Y => a * Y + b :=
    .of_le (C := A) hε ⟨C a * X + C b, by simp⟩ fun Y hY => by
      simpa only [neg_mul] using h1 Y hY
  have h3 : S2Eq (fun Y => F (γ Y) - P.eval (log (γ Y))) fun _ => 0 := by
    refine ⟨0, by simp, fun n => ?_⟩
    simp only [eval_zero, sub_zero]
    set K : ℝ := (1 + |b| + A) / |a| with hK
    have hK0 : 0 ≤ K := by positivity
    have h4 (Y : ℝ) (hY : 0 ≤ Y) : |Y| ≤ K * (1 + |log (γ Y)|) := by
      have h5 := h1 Y hY
      have h6 : A * exp (-(ε * Y)) ≤ A :=
        mul_le_of_le_one_right hA (exp_le_one_iff.2 (by nlinarith))
      have h7 : |a| * |Y| ≤ |log (γ Y)| + |b| + A := by
        rw [← abs_mul, show a * Y = log (γ Y) - b - (log (γ Y) - (a * Y + b)) by ring]
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _)) (h5.trans h6))
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 ha), mul_comm]
      nlinarith [abs_nonneg b, abs_nonneg (log (γ Y))]
    have h5 (m : ℕ) : Tendsto (fun Y => |F (γ Y) - P.eval (log (γ Y))| * |log (γ Y)| ^ m) atTop
        (𝓝 0) := by
      have := ((hF m).comp hl).abs
      simpa [abs_mul, abs_pow, Function.comp_def] using this
    have h6 : Tendsto (fun Y => (F (γ Y) - P.eval (log (γ Y))) * Y ^ n) atTop (𝓝 0) := by
      have h7 := ((h5 0).add (h5 n)).const_mul (K ^ n * 2 ^ (n - 1))
      rw [add_zero, mul_zero] at h7
      refine squeeze_zero_norm' ?_ h7
      filter_upwards [eventually_ge_atTop 0] with Y hY
      rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_zero, mul_one]
      have h8 : |Y| ^ n ≤ K ^ n * (2 ^ (n - 1) * (1 + |log (γ Y)| ^ n)) := by
        refine (pow_le_pow_left₀ (abs_nonneg _) (h4 Y hY) n).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa using add_pow_le zero_le_one (abs_nonneg (log (γ Y))) n
      refine (mul_le_mul_of_nonneg_left h8 (abs_nonneg _)).trans_eq ?_
      ring
    refine (h6.comp tendsto_log_atTop).congr fun x => rfl
  refine (h3.add (h2.poly P)).congr (fun Y _ => by ring) fun Y => by ring

theorem _root_.QED.Polylog.ReparNear.bound {f : ℝ → ℝ} {a b : ℝ}
    (h : ReparNear f (C a * X + C b)) : ∃ A, ∀ Y, 0 ≤ Y → |f Y - (a * Y + b)| ≤ A := by
  obtain ⟨ε, A, hε, hA, h1⟩ := h
  refine ⟨A, fun Y hY => ?_⟩
  have h2 := h1 Y hY
  simp only [eval_add, eval_mul, eval_C, eval_X] at h2
  exact h2.trans (mul_le_of_le_one_right hA (exp_le_one_iff.2 (by nlinarith)))

/-- Words at a point that tends to infinity. -/
theorem s2Eq_word_top {γ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hγ : ∀ Y, 0 < γ Y)
    (h : ReparNear (fun Y => log (γ Y)) (C a * X + C b)) {v : List ℝ} (hv : ∀ r ∈ v, 0 ≤ r) :
    S2Eq (fun Y => mword v (γ Y)) fun Y => (mwordAsym v).eval (a * Y + b) := by
  obtain ⟨A, h1⟩ := h.bound
  refine s2Eq_comp (mword_expansion_atTop hv) ha.ne' h ?_
  refine (tendsto_exp_atTop.comp (tendsto_atTop_mono' atTop (f₁ := fun Y => a * Y + (b - A)) ?_
    (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)))).congr
    fun Y => exp_log (hγ Y)
  filter_upwards [eventually_ge_atTop 0] with Y hY
  linarith [(abs_le.1 (h1 Y hY)).1]

/-- Words at a point that tends to zero. -/
theorem s2Eq_word_bot {γ : ℝ → ℝ} {a b : ℝ} (ha : a < 0) (hγ : ∀ Y, 0 < γ Y)
    (h : ReparNear (fun Y => log (γ Y)) (C a * X + C b)) {v : List ℝ} (hv : ∀ r ∈ v, 0 ≤ r) :
    S2Eq (fun Y => mword v (γ Y)) fun Y => h6Pow (a * Y + b) v := by
  obtain ⟨A, h1⟩ := h.bound
  have hl : Tendsto γ atTop (𝓝[>] 0) := by
    have h2 : Tendsto (fun Y => a * Y + (b + A)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atTop_of_neg ha)
    have h3 : Tendsto (fun Y => log (γ Y)) atTop atBot := by
      refine tendsto_atBot.2 fun M => ?_
      filter_upwards [tendsto_atBot.1 h2 M, eventually_ge_atTop 0] with Y h3 hY
      linarith [(abs_le.1 (h1 Y hY)).2]
    exact (tendsto_exp_atBot_nhdsGT.comp h3).congr fun Y => exp_log (hγ Y)
  by_cases hz : ∀ r ∈ v, r = 0
  · have h2 : I4OuterLogExpansion (𝓝[>] 0) (mword v)
        (X ^ v.length * C ((v.length.factorial : ℝ))⁻¹) := fun n => by
      refine tendsto_const_nhds.congr fun x => ?_
      rw [mword_zeros hz, eval_mul, eval_pow, eval_X, eval_C, div_eq_mul_inv, sub_self, zero_mul]
    refine (s2Eq_comp h2 ha.ne h hl).congr (fun _ _ => rfl) fun Y => ?_
    rw [h6Pow, ite_eq_left hz, eval_mul, eval_pow, eval_X, eval_C, div_eq_mul_inv]
  · refine (s2Eq_comp (mword_expansion_zero hv hz) ha.ne h hl).congr (fun _ _ => rfl) fun Y => ?_
    rw [h6Pow, ite_eq_right hz, eval_zero]

/-! ### A table -/

/-- **The limit of a table on a ray.** `L v Y` is the limit of the word `v` in `g`. -/
theorem RayLetters.table {d : ℕ → ℝ → ℝ} {big : ℕ → Bool} {ρ : ℕ → ℝ} {x : ℝ}
    (h : RayLetters d big ρ) (ς : ℝ) (hx : 0 < x) {S : ℝ → ℕ → ℝ} {G : ℕ → ℝ} {γ : ℝ → ℝ}
    {L : List ℕ → ℝ → ℝ} (hS : ∀ Y i, S Y i = exp (ς * Y) * d i (exp (-Y)))
    (hL : ∀ v, S2Eq (fun Y => mword (v.map G) (γ Y)) (L v)) (T : List I1TabTerm) :
    S2Eq (fun Y => i1TabSum (S Y) G T (exp (ς * Y) * x) (γ Y)) fun Y =>
      (T.map fun c => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
        RayLetters.lim big ρ x (ς * Y) c.2.2.2.1 * L c.2.2.2.2 Y).sum := by
  refine S2Eq.list_sum T fun c _ => ((S2Eq.const _).mul ?_).mul (hL _)
  refine (h.word ς hx c.2.2.2.1).congr (fun Y _ => ?_) fun _ => rfl
  rw [List.map_congr_left fun i _ => hS Y i]

end QED.ThreeLoopE

end
