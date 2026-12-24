/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordScale
public import QED.Polylog.WordExpansionSwap
public import QED.ThreeLoopE.SetEI1S2Swap

/-!
# Words whose letters depend on a second variable

* `h6_scale`: a word whose letters and argument are multiplied by the same number.
* `h6_letters`: a word at a fixed point converges, with a rate, when its letters converge.
* `h6_word_exp`: a word at `exp Y` for `Y → ∞`.
* `h6_letter`: a criterion for `WexpLetter`.
* `h6_slice`: a function of class `WexpMem` at a fixed first variable.
* `h6_fp_inv`: finite parts under `t ↦ 1 / t`.
-/

@[expose] public section

open Set Real Filter Topology QED.Polylog

namespace QED.ThreeLoopE

/-! ### Scaling -/

/-- Powers of `Z` for words in the zero letter. -/
noncomputable def h6Pow (Z : ℝ) (w : List ℝ) : ℝ :=
  if ∀ r ∈ w, r = 0 then Z ^ w.length / (w.length.factorial : ℝ) else 0

theorem h6_scale_reg {l : ℝ} (hl : 0 < l) {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) :
    MwordReg (𝓝[>] 0) (fun x => mword (w.map (l * ·)) (l * x)) (h6Pow (log l) w) := by
  have hw' : ∀ r ∈ w.map (l * ·), 0 ≤ r := fun r hr => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    exact mul_nonneg hl.le (hw s hs)
  by_cases h : ∀ r ∈ w, r = 0
  · have hz : MwordZeros (0 : ℝ) (w.map (l * ·)) := fun r hr => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      simp [h s hs]
    have h1 := (((mwordReg_const (𝓝[>] (0 : ℝ)) (log l)).add (mwordReg_log _)).pow
      w.length).mul (mwordReg_const _ ((w.length.factorial : ℝ)⁻¹))
    rw [add_zero, ← div_eq_mul_inv] at h1
    rw [h6Pow, ite_eq_left h]
    refine h1.congr ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [mword, mwordK_of_zeros hz, log_mul hl.ne' (ne_of_gt hx), List.length_map]
    ring
  · have hz : ¬MwordZeros (0 : ℝ) (w.map (l * ·)) := fun hz => h fun r hr => by
      have := hz _ (List.mem_map_of_mem hr)
      exact (mul_eq_zero.1 this).resolve_left hl.ne'
    rw [h6Pow, ite_eq_right h]
    obtain ⟨C, hC, h1⟩ := mwordK_local_bound (K := mwordKernel) (o := 0) (B := 2) (b := 1)
      (fun r hr => mwordGood_real (.inl (hw' r hr))) one_lt_two (ε := 1 / 4) (by norm_num) le_rfl
    refine mwordReg_of_le_zero (A := C * l ^ (1 / 4 : ℝ)) (δ := 1 / 4) (g := fun _ => 0)
      (by norm_num) ?_ (mwordReg_const _ 0)
    filter_upwards [Ioo_mem_nhdsGT (show 0 < l⁻¹ by positivity)] with x hx
    have h2 : l * x ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hx.2.le hl.le
      rwa [mul_inv_cancel₀ hl.ne'] at this
    have h3 := (h1 (l * x) ⟨mul_pos hl hx.1, h2⟩).2 hz
    rw [mul_rpow hl.le hx.1.le, ← mul_assoc] at h3
    rw [sub_zero]
    exact h3

/-- **Scaling.** -/
theorem h6_scale {l : ℝ} (hl : 0 < l) {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) {x : ℝ} (hx : 0 < x) :
    mword (w.map (l * ·)) (l * x) = mwordConv (fun u => mword u x) (h6Pow (log l)) w := by
  induction w generalizing x with
  | nil => simp [mwordConv, h6Pow]
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have hw' : ∀ r ∈ w, 0 ≤ r := fun r hr => hw r (List.mem_cons_of_mem _ hr)
    have hs : ∀ r ∈ (a :: w).map (l * ·), 0 ≤ r := fun r hr => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      exact mul_nonneg hl.le (hw s hs)
    refine mword_eq_of_deriv (B := x + 1) (c := h6Pow (log l) (a :: w))
      (f := fun x => mword ((a :: w).map (l * ·)) (l * x))
      (g := fun x => mwordConv (fun u => mword u x) (h6Pow (log l)) (a :: w))
      (d := fun x => (x + a)⁻¹ * mwordConv (fun u => mword u x) (h6Pow (log l)) w)
      (fun y hy => ?_) (fun y hy => ?_) (h6_scale_reg hl hw) ?_
      (show x ∈ Ioo 0 (x + 1) from ⟨hx, by linarith⟩)
    · have hy := hy.1
      have h1 := (mword_hasDerivAt hs (mul_pos hl hy)).comp y ((hasDerivAt_id y).const_mul l)
      refine h1.congr_deriv ?_
      rw [ih hw' hy]
      have : y + a ≠ 0 := by positivity
      field_simp
    · have h := mwordConv_hasDerivAt (F := fun x u => mword (a :: u) x) (g := h6Pow (log l))
        (w := w) (x := y) fun u v huv => mword_hasDerivAt (a := a) (w := u) (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact ha
          · exact hw' r (huv ▸ List.mem_append_left _ hr)) hy.1
      rw [mwordConv_mul] at h
      simpa [mwordConv] using h.const_add (h6Pow (log l) (a :: w))
    · have h := mwordConv_rec (β := ℝ) (P := fun G => MwordReg (𝓝[>] 0) G 0)
        (fun _ _ h h' => by simpa using h.add h') (F := fun x u => mword (a :: u) x)
        (G := fun _ => h6Pow (log l)) (w := w) fun u v huv => by
          have := mword_reg_zero (w := a :: u) fun r hr => by
            rcases List.mem_cons.1 hr with rfl | hr
            · exact ha
            · exact hw' r (huv ▸ List.mem_append_left _ hr)
          simpa using this.mul (mwordReg_const _ (h6Pow (log l) v))
      simpa [mwordConv] using (mwordReg_const _ (h6Pow (log l) (a :: w))).add h

/-! ### Convergence of the letters -/

theorem _root_.QED.ThreeLoopE.S2Eq.congr {g h g' h' : ℝ → ℝ} (H : S2Eq g g')
    (e : ∀ Y, 0 ≤ Y → g Y = h Y) (e' : ∀ Y, g' Y = h' Y) : S2Eq h h' := by
  obtain ⟨P, h1, h2⟩ := H
  refine ⟨P, fun Y => (h1 Y).trans (e' Y), i4_outer_log_expansion_congr h2 ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx using e _ (log_nonneg hx)

/-- A power bound near `y = exp (-Y) = 0`. -/
theorem h6_eq_of_ev {g : ℝ → ℝ} {c C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ y in 𝓝[>] (0 : ℝ), |g (-log y) - c| ≤ C * y ^ δ) : S2Eq g fun _ => c := by
  refine ⟨.C c, by simp, ?_⟩
  refine mword_remainder_atTop (A := C) hδ ?_ |> fun k n => by simpa using k n
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually h, eventually_gt_atTop 0] with x h1 hx
  rw [log_inv, neg_neg, inv_rpow hx.le, ← rpow_neg hx.le] at h1
  rw [Polynomial.eval_C]
  exact h1

/-- **Convergence of the letters.** The letters are identically `0` or have a positive limit with
the rate `O(y)`, `y = exp (-Y)`. -/
theorem h6_letters {ι : Type*} {d : ι → ℝ → ℝ} {k : ι → ℝ} {w : List ι}
    (h : ∀ i ∈ w, ((∀ y, d i y = 0) ∧ k i = 0) ∨
      0 < k i ∧ ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0, |d i y - k i| ≤ C * y) {x : ℝ} (hx : 0 < x) :
    S2Eq (fun Y => mword (w.map (d · (exp (-Y)))) x) fun _ => mword (w.map k) x := by
  classical
  set b : ι → Bool := fun i => decide (k i ≠ 0) with hb
  obtain ⟨m, M, N, hS⟩ : ∃ m M N, MwordSplit d k b m M N w := by
    refine MwordSplit.of_forall fun i hi => ?_
    rcases h i hi with ⟨h1, h2⟩ | ⟨h1, C, h2⟩
    · refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
      · simp [hb, h2]
      · simp [h2]
      · simp [h2]
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hy : 0 < y := hy
        simp [h1, h2, hy.le]
    · exact MwordSplit.of_lead (n := 0) h1 (by simpa using h2) (by simp [hb, h1.ne']) (by simp)
  have hzero (v : List ι) (hv : ∀ i ∈ v, i ∈ w) (hv' : ∀ i ∈ v, b i = false) (y : ℝ) :
      MwordZeros (0 : ℝ) (v.map (d · y)) := fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    have h0 : k i = 0 := by simpa [hb] using hv' i hi
    exact ((h i (hv i hi)).resolve_right fun h1 => h1.1.ne' h0).1 y
  have htail (v : List ι) (hv : ∀ i ∈ v, i ∈ w) (y : ℝ) :
      MwordSplit.tail d b y v = if v = [] then 1 else 0 := by
    rcases eq_or_ne v [] with rfl | hn
    · simp [MwordSplit.tail, mwordInf, mwordAsym]
    · rw [ite_eq_right hn, MwordSplit.tail]
      split_ifs with h1
      · exact mwordInf_zeros (hzero v hv h1 y) (by simpa using hn)
      · rfl
  obtain ⟨δ, hδ, C, h1⟩ := hS.compare (fun v hv hv' => by
    have e : (fun y _ => mwordInf (v.map (d · y)) : ℝ → ℝ → ℝ) =
        fun _ _ => if v = [] then 1 else 0 := by
      funext y x
      rw [← htail v hv y, MwordSplit.tail, ite_eq_left hv']
    rw [e]
    exact mwordSlow_const _) fun i hi => hi
  refine h6_eq_of_ev (C := C) hδ ?_
  have hs : ∀ᶠ y in 𝓝[>] (0 : ℝ), √y ≤ x := by
    have : Tendsto (fun y : ℝ => √y) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (this.eventually_lt_const hx).mono fun y hy => hy.le
  filter_upwards [h1, hs, Ioo_mem_nhdsGT (inv_pos.2 hx)] with y h1 h2 h3
  have h4 := h1 x ⟨h2, by rw [le_inv_comm₀ hx h3.1]; exact h3.2.le⟩
  have h5 : mwordConv (fun u => mword (u.map k) x) (MwordSplit.tail d b y) w =
      mword (w.map k) x := by
    rw [mwordConv_congr (f' := fun u => mword (u.map k) x) (g' := fun v => if v = [] then 1 else 0)
      fun u v huv => by rw [htail v (fun i hi => huv ▸ List.mem_append_right _ hi) y]]
    clear * -
    suffices H : ∀ (f : List ι → ℝ) (w : List ι),
        mwordConv f (fun v => if v = [] then 1 else 0) w = f w from H _ w
    intro f w
    induction w generalizing f with
    | nil => simp [mwordConv]
    | cons a w ih => simp [mwordConv, ih]
  rw [h5] at h4
  rw [neg_neg, exp_log h3.1]
  exact h4

/-- A word at `exp Y`. -/
theorem h6_word_exp {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) : S2Eq (fun Y => mword w (exp Y))
    fun Y => mwordConv (fun u => Y ^ u.length / (u.length.factorial : ℝ)) mwordInf w := by
  refine ⟨mwordAsym w, mwordAsym_eval_conv w, i4_outer_log_expansion_congr
    (mword_expansion_atTop hw) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [exp_log hx]

/-! ### Membership -/

/-- Letters `y ^ m * d y`, where `d` has a positive limit with the rate `O(y)` and a positive lower
bound; here `y = exp (-Y)`. -/
theorem h6_letter {c d : ℝ → ℝ} {m γ μ C : ℝ} (hc : Measurable c) (hγ : 0 < γ) (hμ : 0 < μ)
    (hC : 0 ≤ C) (h : ∀ y, 0 < y → y ≤ 1 → μ ≤ d y ∧ |d y - γ| ≤ C * y)
    (e : ∀ Y, 0 ≤ Y → c Y = exp (-(m * Y)) * d (exp (-Y))) : WexpLetter m c := by
  refine ⟨hc, γ, μ, C, 1, hγ, hμ, hC, one_pos, fun Y hY => ?_⟩
  obtain ⟨h1, h2⟩ := h (exp (-Y)) (exp_pos _) (exp_le_one_iff.2 (by linarith))
  have hE := exp_pos (-(m * Y))
  rw [e Y hY]
  constructor
  · nlinarith
  · rw [show exp (-(m * Y)) * d (exp (-Y)) - γ * exp (-(m * Y)) =
      exp (-(m * Y)) * (d (exp (-Y)) - γ) by ring, abs_mul, abs_of_pos hE,
      show -(m * Y) - 1 * Y = -(m * Y) + -Y by ring, exp_add]
    nlinarith

/-- A one-variable function of the class, translated. -/
theorem h6_wexpE_shift {h : ℝ → ℝ} (hh : WexpE h) (a : ℝ) : WexpE fun X => h (X + a) := by
  have hc : Continuous h := WexpFam.cont hh 0 le_rfl
  obtain ⟨P, Q, h1, h2⟩ := hh.expansion
  have key {ς : ℝ} {R : Polynomial ℝ} (h1 : WexpRate ς 0 fun X _ => h X - R.eval X) :
      WexpRate ς 0 fun X _ => h (X + a) - R.eval (X + a) := by
    obtain ⟨e, he, h1⟩ := h1
    refine ⟨e, he, fun ε h3 h4 => ?_⟩
    obtain ⟨C, hC, h1⟩ := h1 ε h3 h4
    refine ⟨C * exp (ς * ε * a), by positivity, fun X Y _ => ?_⟩
    refine (h1 (X + a) 0 le_rfl).trans (le_of_eq ?_)
    rw [mul_assoc C, ← exp_add]
    ring_nf
  have poly (R : Polynomial ℝ) : WexpPoly 0 fun X _ => R.eval (X + a) := by
    have := (WexpFam.cont (WexpE.poly R) 0 le_rfl)
    have h3 (R : Polynomial ℝ) : WexpPoly 0 fun X _ => R.eval X := by
      induction R using Polynomial.induction_on' with
      | add p q hp hq => simpa using hp.add hq
      | monomial n c =>
        simpa using WexpPoly.mono (a := 0) n (fun _ => c) measurable_const |c| fun Y _ => by simp
    simpa using h3 (R.comp (.X + .C a))
  exact ⟨(hc.measurable.comp (measurable_id.add_const a)).comp measurable_fst,
    fun _ _ => by fun_prop, ⟨_, poly P, key h1⟩, ⟨_, poly Q, key h2⟩⟩

/-- **A function of the class at a fixed first variable.** -/
theorem h6_slice {f : ℝ → ℝ → ℝ} (hf : WexpMem {0, 1} f) (a : ℝ) {M : Set ℝ} (h0 : 0 ∈ M) :
    WexpMem M fun _ Y => f a Y := by
  have hY (k : ℕ) : WexpMem M fun _ Y => Y ^ k :=
    (WexpMem.ray k h0 (.const 1)).congr fun _ _ _ => by simp
  induction hf with
  | @ray k m hm h hh =>
    refine (hY k).mul ?_
    rcases hm with rfl | rfl
    · simpa using WexpMem.const h0 (h a)
    · refine (WexpMem.right_var h0 (h6_wexpE_shift hh a) (.inl rfl)).congr fun X Y _ => ?_
      ring_nf
  | @small b hb s hs =>
    obtain ⟨C, hC, h1⟩ := hs.grow 1 one_pos
    refine .small hb (.of_poly ?_)
    simpa using WexpPoly.mono (a := b) 0 (s a)
      (hs.meas.comp (measurable_const.prodMk measurable_id)) (C * exp |a|) fun Y hY => by
        have := h1 a Y hY
        rwa [exp_add, one_mul, ← mul_assoc] at this
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ hfg h1 => exact h1.congr fun X Y hY => hfg a Y hY

/-! ### Inversion -/

theorem h6_hasFP_inv {f : ℝ → ℝ} {c : ℝ} : HasFP (fun x => f x⁻¹) c ↔ HasFP f c :=
  ⟨fun h => by simpa using h.comp_inv, HasFP.comp_inv⟩

theorem h6_fp_inv (f : ℝ → ℝ) : (FP fun x => f x⁻¹) = FP f := by
  by_cases h : FPable f
  · exact (h.hasFP.comp_inv).fp_eq
  · have h' : ¬FPable fun x => f x⁻¹ := fun ⟨c, hc⟩ => h ⟨c, h6_hasFP_inv.1 hc⟩
    rw [FP, FP, dite_eq_right h, dite_eq_right h']

/-! ### Rational functions of `y = exp (-Y)` -/

theorem h6_diff {G : ℝ → ℝ} (h : DifferentiableAt ℝ G 0) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝[>] 0, |G y - G 0| ≤ C * y := by
  obtain ⟨C, hC⟩ := h.hasDerivAt.isBigO_sub.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h1 h2
  have h2 : 0 < y := h2
  rwa [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2] at h1

theorem h6_eq_of_diff {G g : ℝ → ℝ} {c : ℝ} (h : DifferentiableAt ℝ G 0) (hc : G 0 = c)
    (e : ∀ Y, g Y = G (exp (-Y))) : S2Eq g fun _ => c := by
  obtain ⟨C, hC⟩ := h6_diff h
  refine h6_eq_of_ev (C := C) one_pos ?_
  filter_upwards [hC, self_mem_nhdsWithin] with y h1 h2
  rwa [e, neg_neg, exp_log h2, rpow_one, ← hc]

/-- A criterion for letters `y ^ m * d y`. -/
theorem h6_letter_of_diff {c d : ℝ → ℝ} {m : ℝ} (hc : Measurable c)
    (h1 : ContinuousOn d (Icc 0 1)) (h2 : DifferentiableAt ℝ d 0)
    (h3 : ∀ y ∈ Icc (0 : ℝ) 1, 0 < d y)
    (e : ∀ Y, c Y = exp (-(m * Y)) * d (exp (-Y))) : WexpLetter m c := by
  obtain ⟨y₀, hy₀, hμ⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) h1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h1
  obtain ⟨C, hC⟩ := h6_diff h2
  obtain ⟨δ, hδ, hC⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hC
  have hδ : 0 < δ := hδ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 h0)
  refine h6_letter (γ := d 0) (μ := d y₀) (C := |C| + 2 * B / δ) hc (h3 0 h0) (h3 y₀ hy₀)
    (by positivity) (fun y hy hy1 => ⟨hμ ⟨hy.le, hy1⟩, ?_⟩) fun Y _ => e Y
  have p1 : 0 ≤ |C| * y := by positivity
  have p2 : 0 ≤ 2 * B / δ * y := by positivity
  rw [add_mul]
  rcases lt_or_ge y δ with h | h
  · have h4 : |d y - d 0| ≤ C * y := hC ⟨hy, h⟩
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self C) hy.le
    linarith
  · have h4 := hB y ⟨hy.le, hy1⟩
    have h5 := hB 0 h0
    have h6 : 2 * B ≤ 2 * B / δ * y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have h7 := abs_sub (d y) (d 0)
    rw [Real.norm_eq_abs] at h4 h5
    linarith

/-- Deconcatenation products. -/
theorem _root_.QED.ThreeLoopE.S2Eq.conv {ι : Type*} {F F' G G' : ℝ → List ι → ℝ} {w : List ι}
    (hF : ∀ u, S2Eq (fun Y => F Y u) fun Y => F' Y u)
    (hG : ∀ u, S2Eq (fun Y => G Y u) fun Y => G' Y u) :
    S2Eq (fun Y => mwordConv (F Y) (G Y) w) fun Y => mwordConv (F' Y) (G' Y) w := by
  induction w generalizing F F' with
  | nil => exact (hF []).mul (hG [])
  | cons a w ih => exact ((hF []).mul (hG _)).add (ih fun u => hF (a :: u))

theorem _root_.QED.ThreeLoopE.S2Eq.list_sum {α : Type*} (L : List α) {F F' : α → ℝ → ℝ}
    (h : ∀ a ∈ L, S2Eq (F a) (F' a)) :
    S2Eq (fun Y => (L.map fun a => F a Y).sum) fun Y => (L.map fun a => F' a Y).sum := by
  induction L with
  | nil => simpa using S2Eq.const 0
  | cons a L ih =>
    simpa using (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

end QED.ThreeLoopE

end
