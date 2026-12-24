/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.FinitePartRepar
public import QED.Polylog.WordExpansionSwap
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Polynomial

/-!
# The swap rule for expansions with rays of slope `-1`, `0` and `1`

* `WexpMem.neg`: reflection `X ↦ -X`;
* `WexpMem.mul_decay_right`: a kernel that vanishes at `x = ∞` absorbs the rays with `m < 0`;
* `WexpMem.near`: along a line `X = T + a Y` a function of the class is a polynomial in `Y` up to
  an exponentially small error;
* `wexp_swap_pos`, `wexp_swap_neg`, `wexp_swap_both`: the defect of the swap on either side of
  `y = 1`, in terms of the limits on the rays.
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology

namespace QED.Polylog

variable {M M' : Set ℝ} {f g : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {a : ℝ} {F F' : ℝ → ℝ → ℝ} {A c c' : ℝ}

/-! ### Reflection -/

theorem WexpRate.neg {ς : ℝ} (hg : WexpRate ς a g) : WexpRate (-ς) a fun X Y => g (-X) Y := by
  obtain ⟨e, he, hg⟩ := hg
  refine ⟨e, he, fun ε h1 h2 => ?_⟩
  obtain ⟨C, hC, hg⟩ := hg ε h1 h2
  exact ⟨C, hC, fun X Y hY => (hg (-X) Y hY).trans_eq (by ring_nf)⟩

theorem WexpPoly.neg (hg : WexpPoly a g) : WexpPoly a fun X Y => g (-X) Y := by
  induction hg with
  | mono k c hc C h =>
    have := WexpPoly.mono k (fun Y => (-1) ^ k * c Y) (hc.const_mul _) C fun Y hY => by
      simpa [abs_mul] using h Y hY
    convert this using 3 with X Y
    rw [neg_pow]
    ring
  | add _ _ h1 h2 => exact h1.add h2

theorem WexpFam.neg (hf : WexpFam a f) : WexpFam a fun X Y => f (-X) Y := by
  obtain ⟨P, hP, h1⟩ := hf.left
  obtain ⟨Q, hQ, h2⟩ := hf.right
  exact ⟨hf.meas.comp (measurable_fst.neg.prodMk measurable_snd),
    fun Y hY => (hf.cont Y hY).comp continuous_neg,
    ⟨_, hQ.neg, by simpa using h2.neg⟩, ⟨_, hP.neg, h1.neg⟩⟩

theorem WexpE.neg (hh : WexpE h) : WexpE fun X => h (-X) := WexpFam.neg hh

theorem WexpMem.neg (hf : WexpMem M f) (hM : ∀ m ∈ M, -m ∈ M') :
    WexpMem M' fun X Y => f (-X) Y := by
  induction hf with
  | @ray k m hm h hh =>
    exact (WexpMem.ray k (hM m hm) hh.neg).congr fun X Y _ => by ring_nf
  | small ha hs => exact .small ha hs.neg
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ hfg h1 => exact h1.congr fun X Y hY => hfg _ _ hY

theorem WexpMem.mono (hf : WexpMem M f) (hM : M ⊆ M') : WexpMem M' f := by
  induction hf with
  | ray k hm hh => exact .ray k (hM hm) hh
  | small ha hs => exact .small ha hs
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ hfg h1 => exact h1.congr hfg

/-! ### Kernels that absorb a ray -/

/-- A kernel that vanishes at `x = ∞` absorbs the rays with `m < 0`. -/
theorem WexpMem.mul_decay_right (hh : WexpE h) (hr : WexpRate (-1) 0 fun X _ => h X)
    (hf : WexpMem M f) (h0 : 0 ∈ M') (hM : ∀ m ∈ M, m ∈ M' ∨ m < 0) :
    WexpMem M' fun X Y => h X * f X Y := by
  induction hf with
  | @ray k m hm h' hh' =>
    rcases hM m hm with h1 | h1
    · refine ((WexpMem.ray 0 h0 hh).mul (.ray k h1 hh')).congr fun X Y _ => by simp
    · obtain ⟨P', _, h3, _⟩ := hh'.expansion
      have t1 := WexpMem.ray_poly P' h0 hh k m
      obtain ⟨b₁, hb₁, r1⟩ := WexpMem.rate_cross (m := 0) (.inl rfl) h1 hr h3
      obtain ⟨b₂, hb₂, r2⟩ := WexpMem.rate_cross (m := 0) (.inr rfl) h1 hr h3
      obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hb₁ hb₂)
      have hc : Continuous h := WexpFam.cont hh 0 le_rfl
      have hc' : Continuous h' := WexpFam.cont hh' 0 le_rfl
      have hP' := P'.continuous
      have t4 : WexpFam b fun X Y =>
          h (X + 0 * Y) * (h' (X + m * Y) - P'.eval (X + m * Y)) := by
        refine ⟨Continuous.measurable (by fun_prop), fun Y _ => by fun_prop, ⟨_, .zero, ?_⟩,
          ⟨_, .zero, ?_⟩⟩
        · simpa using r1 b ((le_max_left _ _).trans hb.le)
        · simpa using r2 b ((le_max_right _ _).trans hb.le)
      have t5 := (WexpFam.of_poly (WexpTame.pow_right k (-b / 2) (by linarith))).mul t4
      refine (t1.add (.small (by linarith) t5)).congr fun X Y _ => ?_
      simp only [zero_mul, add_zero]
      ring
  | small ha hs =>
    have := WexpFam.mul (show WexpFam 0 fun X _ => h X from hh) hs
    rw [zero_add] at this
    exact .small ha this
  | add _ _ h1 h2 => exact (h1.add h2).congr fun X Y _ => by ring
  | congr _ hfg h1 => exact h1.congr fun X Y hY => by rw [hfg X Y hY]

/-- A kernel that vanishes at `x = 0` absorbs the rays with `m > 0`. -/
theorem WexpMem.mul_decay_left (hh : WexpE h) (hr : WexpRate 1 0 fun X _ => h X)
    (hf : WexpMem M f) (h0 : 0 ∈ M') (hM : ∀ m ∈ M, m ∈ M' ∨ 0 < m) :
    WexpMem M' fun X Y => h X * f X Y := by
  have h1 := WexpMem.mul_decay_right (M' := Neg.neg ⁻¹' M') hh.neg hr.neg
    (hf.neg (M' := Neg.neg ⁻¹' M) fun m hm => by simpa using hm) (by simpa using h0)
    fun m hm => (hM (-m) hm).imp id fun h => by linarith
  exact (h1.neg (M' := M') fun m hm => hm).congr fun X Y _ => by simp

/-! ### Behaviour along a line -/

theorem ReparNear.congr' {g g' : ℝ → ℝ} {p : Polynomial ℝ} (hg : ReparNear g p)
    (e : ∀ s, 0 ≤ s → g s = g' s) : ReparNear g' p := by
  obtain ⟨ε, C, h0, hC, h1⟩ := hg
  exact ⟨ε, C, h0, hC, fun s hs => e s hs ▸ h1 s hs⟩

theorem reparNear_poly (p : Polynomial ℝ) : ReparNear (fun s => p.eval s) p :=
  ⟨1, 0, one_pos, le_rfl, fun s _ => by simp⟩

theorem WexpE.near (hh : WexpE h) (T b : ℝ) : ∃ p, ReparNear (fun Y => h (T + b * Y)) p := by
  obtain ⟨P, Q, ⟨e, he, h1⟩, e', he', h2⟩ := hh.expansion
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · obtain ⟨C, hC, h1⟩ := h1 _ (half_pos he) (half_lt_self he)
    refine ⟨P.comp (.C T + .C b * .X), e / 2 * -b, C * exp (e / 2 * T),
      mul_pos (half_pos he) (by linarith), by positivity, fun Y _ => ?_⟩
    have := h1 (T + b * Y) 0 le_rfl
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    refine this.trans_eq ?_
    rw [mul_assoc C, ← exp_add]
    ring_nf
  · exact ⟨_, by simpa using ReparNear.const (h T)⟩
  · obtain ⟨C, hC, h2⟩ := h2 _ (half_pos he') (half_lt_self he')
    refine ⟨Q.comp (.C T + .C b * .X), e' / 2 * b, C * exp (-(e' / 2 * T)),
      mul_pos (half_pos he') hb, by positivity, fun Y _ => ?_⟩
    have := h2 (T + b * Y) 0 le_rfl
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    refine this.trans_eq ?_
    rw [mul_assoc C, ← exp_add]
    ring_nf

/-- Along the line `X = T + b Y` a function of the class is a polynomial in `Y`, up to an
exponentially small error. -/
theorem WexpMem.near (hf : WexpMem M f) (T b : ℝ) :
    ∃ p, ReparNear (fun Y => f (T + b * Y) Y) p := by
  induction hf with
  | @ray k m hm h hh =>
    obtain ⟨p, hp⟩ := hh.near T (b + m)
    refine ⟨_, ((reparNear_poly (.X ^ k)).mul hp).congr' fun Y _ => ?_⟩
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    ring_nf
  | @small a ha s hs =>
    have h1 : 0 < |b| + 1 := by positivity
    obtain ⟨C, hC, h2⟩ := hs.grow (-a / 2 / (|b| + 1)) (div_pos (by linarith) h1)
    set ε := -a / 2 / (|b| + 1) with hε
    have h3 : ε * (|b| + 1) = -a / 2 := by rw [hε]; field_simp
    have h4 : 0 < ε := div_pos (by linarith) h1
    refine ⟨0, -a / 2, C * exp (ε * |T|), by linarith, by positivity, fun Y hY => ?_⟩
    rw [Polynomial.eval_zero, sub_zero, mul_assoc, ← exp_add]
    refine (h2 _ Y hY).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC)
    have h5 : |T + b * Y| ≤ |T| + |b| * Y := by
      simpa [abs_mul, abs_of_nonneg hY] using abs_add_le T (b * Y)
    have h6 := mul_le_mul_of_nonneg_left h5 h4.le
    nlinarith
  | add _ _ h1 h2 =>
    obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    exact ⟨_, hp.add hq⟩
  | congr _ hfg h1 =>
    obtain ⟨p, hp⟩ := h1
    exact ⟨p, hp.congr' fun Y hY => hfg _ _ hY⟩

/-- The polynomial is the one given by a limit. -/
theorem ReparNear.eq_of_tendsto {g : ℝ → ℝ} {p q : Polynomial ℝ} (hp : ReparNear g p)
    (hq : Tendsto (fun Y => g Y - q.eval Y) atTop (𝓝 0)) : p = q := by
  have h1 : Tendsto (fun Y => (q - p).eval Y) atTop (𝓝 0) := by
    simpa using hp.tendsto.sub hq
  obtain ⟨h2, _⟩ := (Polynomial.tendsto_nhds_iff _).1 h1
  exact (sub_eq_zero.1 (Polynomial.leadingCoeff_eq_zero.1 h2)).symm

/-! ### Fixed `Y` -/

theorem WexpFam.fix (hf : WexpFam a f) {Y₀ : ℝ} (h0 : 0 ≤ Y₀) : WexpE fun X => f X Y₀ := by
  have key {ς : ℝ} {P : ℝ → ℝ → ℝ} (hP : WexpPoly a P)
      (h1 : WexpRate ς a fun X Y => f X Y - P X Y) :
      ∃ P, WexpPoly 0 P ∧ WexpRate ς 0 fun X Y => f X Y₀ - P X Y := by
    refine ⟨fun X _ => P X Y₀, ?_, ?_⟩
    · clear h1
      induction hP with
      | mono k c hc C h => exact .mono k (fun _ => c Y₀) measurable_const |c Y₀| fun Y _ => by simp
      | add _ _ h1 h2 => exact h1.add h2
    · obtain ⟨e, he, h1⟩ := h1
      refine ⟨e, he, fun ε h2 h3 => ?_⟩
      obtain ⟨C, hC, h1⟩ := h1 ε h2 h3
      refine ⟨C * exp (a * Y₀), by positivity, fun X Y _ => (h1 X Y₀ h0).trans_eq ?_⟩
      rw [mul_assoc C, ← exp_add]
      ring_nf
  obtain ⟨P, hP, h1⟩ := hf.left
  obtain ⟨Q, hQ, h2⟩ := hf.right
  exact ⟨hf.meas.comp (measurable_fst.prodMk measurable_const), fun _ _ => hf.cont Y₀ h0,
    key hP h1, key hQ h2⟩

/-- Translation in the one-variable class. -/
theorem WexpE.shift (hh : WexpE h) (t : ℝ) : WexpE fun X => h (X + t) := by
  have := (wexpFam_ray hh 0 t one_pos).fix zero_le_one
  simpa using this

theorem WexpMem.fix (hf : WexpMem M f) {Y₀ : ℝ} (h0 : 0 ≤ Y₀) : WexpE fun X => f X Y₀ := by
  induction hf with
  | @ray k m hm h hh => exact (WexpE.const (Y₀ ^ k)).mul (hh.shift (m * Y₀))
  | small _ hs => exact hs.fix h0
  | add _ _ h1 h2 => exact h1.add h2
  | congr _ hfg h1 => simpa only [hfg _ Y₀ h0] using h1

/-! ### Inversions of iterated finite parts -/

theorem ae_dlog_inv {p : ℝ → Prop} (h : ∀ᵐ x ∂dlogMeasure, p x) :
    ∀ᵐ x ∂dlogMeasure, p x⁻¹ := by
  rw [ae_dlog_iff] at h ⊢
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h
  filter_upwards [this] with s hs
  rwa [← exp_neg]

theorem HasIterFP.inv_fst (H : HasIterFP F A) : HasIterFP (fun x y => F x⁻¹ y) A := by
  obtain ⟨G, h1, h2⟩ := H
  exact ⟨G, h1.mono fun y hy => hy.comp_inv, h2⟩

theorem HasIterFP.inv_snd (H : HasIterFP F A) : HasIterFP (fun x y => F x y⁻¹) A := by
  obtain ⟨G, h1, h2⟩ := H
  exact ⟨fun y => G y⁻¹, ae_dlog_inv (p := fun y => HasFP (fun x => F x y) (G y)) h1,
    h2.comp_inv⟩

theorem HasSwapDefect.inv_fst (H : HasSwapDefect F c) :
    HasSwapDefect (fun x y => F x⁻¹ y) c := by
  obtain ⟨A, B, h1, h2, h3⟩ := H
  exact ⟨A, B, h1.inv_fst, h2.inv_snd, h3⟩

theorem HasSwapDefect.inv_snd (H : HasSwapDefect F c) :
    HasSwapDefect (fun x y => F x y⁻¹) c := by
  obtain ⟨A, B, h1, h2, h3⟩ := H
  exact ⟨A, B, h1.inv_snd, h2.inv_fst, h3⟩

theorem ae_dlog_ne_one : ∀ᵐ y ∂dlogMeasure, y ≠ 1 := by
  rw [ae_dlog_iff]
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs h
  exact hs (exp_eq_one_iff s |>.1 h)

/-- The line `y = 1` does not matter. -/
theorem HasSwapDefect.congr_ne_one (H : HasSwapDefect F c)
    (e : ∀ x, 0 < x → ∀ y, 0 < y → y ≠ 1 → F x y = F' x y) : HasSwapDefect F' c := by
  obtain ⟨A, B, ⟨G, h1, h2⟩, ⟨G', h1', h2'⟩, h3⟩ := H
  refine ⟨A, B, ⟨G, ?_, h2⟩, ⟨G', ?_, h2'⟩, h3⟩
  · filter_upwards [h1, ae_dlog_pos, ae_dlog_ne_one] with y hy h0 hne
    exact hy.congr fun x hx => e x hx y h0 hne
  · filter_upwards [h1', ae_dlog_pos] with x hx h0
    refine hx.congr_ae ?_
    filter_upwards [ae_dlog_pos, ae_dlog_ne_one] with y hy hne using e x h0 y hy hne

/-! ### The defects -/

theorem fp_comp_inv (φ : ℝ → ℝ) : (FP fun x => φ x⁻¹) = FP φ := by
  by_cases h : FPable φ
  · exact h.hasFP.comp_inv.fp_eq
  · have h' : ¬FPable fun x => φ x⁻¹ := fun ⟨b, hb⟩ => h ⟨b, by simpa using hb.comp_inv⟩
    simp [FP, h, h']

/-- From one side of `y = 1` to the other. -/
theorem HasSwapDefect.side (H : HasSwapDefect (wexpSide true f) c) (σ : Bool) :
    HasSwapDefect (wexpSide σ f) c := by
  cases σ
  · refine H.inv_snd.congr_ne_one fun x hx y hy hne => ?_
    have h1 : y⁻¹ < 1 ↔ ¬y < 1 := by
      rw [inv_lt_one₀ hy, not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne.symm⟩
    unfold wexpSide
    by_cases h2 : y < 1 <;> simp [h1, h2, log_inv]
  · exact H

/-- The profiles on the ray `X = T - Y` are of class E. -/
theorem wexp_profile_pos (hf : WexpMem {0, 1} f) {K : ℕ} {A : ℕ → ℝ → ℝ}
    (hA : ∀ T, Tendsto (fun Y => f (T - Y) Y - ∑ k ∈ Finset.range K, Y ^ k * A k T) atTop (𝓝 0))
    {k : ℕ} (hk : k < K) : ClassE fun v => A k (log v) := by
  obtain ⟨m, hm, h1⟩ := wexp_swapDecomp (F := wexpSide true f) hf
    (.const (mem_singleton 0) 0) (fun x _ y _ => by simp [wexpSide]) hA
  refine ((h1.1 k).const_mul ((-1) ^ k)).congr fun v _ => ?_
  have : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  simp only [hk, ↓reduceIte]
  linear_combination A k (log v) * this

/-- The ray `X = T - Y`. -/
theorem wexp_swap_pos (hf : WexpMem {0, 1} f) {K : ℕ} {A : ℕ → ℝ → ℝ}
    (hA : ∀ T, Tendsto (fun Y => f (T - Y) Y - ∑ k ∈ Finset.range K, Y ^ k * A k T) atTop (𝓝 0))
    (σ : Bool) : HasSwapDefect (wexpSide σ f)
      (-∑ k ∈ Finset.range K, FP fun v => A k (log v) * log v ^ (k + 1) / (k + 1)) := by
  refine HasSwapDefect.side ?_ σ
  obtain ⟨m, hm, h1⟩ := wexp_swapDecomp (F := wexpSide true f) hf
    (.const (mem_singleton 0) 0) (fun x _ y _ => by simp [wexpSide]) hA
  convert h1.hasSwapDefect using 1
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl fun k hk => ?_).trans
    (Finset.sum_subset (Finset.range_mono (Nat.le_succ_of_le hm)) fun k _ hk => ?_)
  · simp only [Finset.mem_range.1 hk, ↓reduceIte]
    have e : (fun v => (-1) ^ k * A k (log v) * (-log v) ^ (k + 1) / (k + 1 : ℝ)) =
        fun v => -1 * (A k (log v) * log v ^ (k + 1) / (k + 1)) := by
      funext v
      rw [neg_pow (log v), pow_succ (-1 : ℝ)]
      have : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
      linear_combination -(A k (log v) * log v ^ (k + 1) / (k + 1)) * this
    rw [e]
    by_cases h : FPable fun v => A k (log v) * log v ^ (k + 1) / (k + 1 : ℝ)
    · rw [(h.hasFP.const_mul (-1)).fp_eq, neg_one_mul]
    · have h' : ¬FPable fun v => -1 * (A k (log v) * log v ^ (k + 1) / (k + 1 : ℝ)) :=
        fun ⟨b, hb⟩ => h ⟨-1 * b, by simpa using hb.const_mul (-1)⟩
      simp only [FP, h, h', dite_false, neg_zero]
  · simp [Finset.mem_range.not.1 hk, hasFP_zero.fp_eq]

/-- The ray `X = T + Y`. -/
theorem wexp_swap_neg (hf : WexpMem {-1, 0} f) {K : ℕ} {B : ℕ → ℝ → ℝ}
    (hB : ∀ T, Tendsto (fun Y => f (T + Y) Y - ∑ k ∈ Finset.range K, Y ^ k * B k T) atTop (𝓝 0))
    (σ : Bool) : HasSwapDefect (wexpSide σ f)
      (-∑ k ∈ Finset.range K, FP fun v => B k (-log v) * log v ^ (k + 1) / (k + 1)) := by
  have h1 : WexpMem {0, 1} fun X Y => f (-X) Y := hf.neg fun m hm => by
    rcases hm with rfl | rfl <;> simp
  refine (wexp_swap_pos h1 (A := fun k T => B k (-T)) (fun T => ?_) σ).inv_fst.congr
    fun x hx y _ => ?_
  · simpa [sub_eq_add_neg, add_comm] using hB (-T)
  · simp [wexpSide, log_inv]

/-- A cutoff in the class: `1` for `X ≤ 0`, `0` for `X ≥ 1`. -/
noncomputable def wexpCut (X : ℝ) : ℝ := max 0 (min 1 (1 - X))

theorem wexpCut_of_nonpos {X : ℝ} (h : X ≤ 0) : wexpCut X = 1 := by
  rw [wexpCut, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem wexpCut_of_one_le {X : ℝ} (h : 1 ≤ X) : wexpCut X = 0 := by
  rw [wexpCut, min_eq_right (by linarith), max_eq_left (by linarith)]

theorem wexpCut_abs_le (X : ℝ) : |wexpCut X| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem wexpCut_rate_right : WexpRate (-1) 0 fun X _ => wexpCut X :=
  ⟨1, one_pos, fun ε h0 h1 => ⟨exp 1, (exp_pos 1).le, fun X Y _ => by
    beta_reduce
    rcases le_total 1 X with h | h
    · rw [wexpCut_of_one_le h, abs_zero]; positivity
    · refine (wexpCut_abs_le X).trans ?_
      rw [← exp_add]
      exact one_le_exp (by nlinarith)⟩⟩

theorem wexpCut_rate_left : WexpRate 1 0 fun X _ => 1 - wexpCut X :=
  ⟨1, one_pos, fun ε h0 h1 => ⟨1, zero_le_one, fun X Y _ => by
    beta_reduce
    rcases le_total X 0 with h | h
    · rw [wexpCut_of_nonpos h, sub_self, abs_zero]; positivity
    · have h2 : |1 - wexpCut X| ≤ 1 := by
        have h3 : 0 ≤ wexpCut X := le_max_left _ _
        have h4 : wexpCut X ≤ 1 := max_le zero_le_one (min_le_left _ _)
        rw [abs_le]
        constructor <;> linarith
      refine h2.trans ?_
      rw [one_mul, zero_mul, add_zero]
      exact one_le_exp (by positivity)⟩⟩

theorem wexpE_cut : WexpE wexpCut := by
  have hc : Continuous wexpCut := by unfold wexpCut; fun_prop
  have one : WexpPoly 0 fun _ _ => 1 := by
    simpa using WexpPoly.mono (a := 0) 0 (fun _ => 1) measurable_const 1 fun Y _ => by simp
  refine ⟨hc.measurable.comp measurable_fst, fun _ _ => hc, ⟨_, one, ?_⟩,
    ⟨_, .zero, by simpa using wexpCut_rate_right⟩⟩
  exact (wexpCut_rate_left.const_mul (.inl rfl) (-1)).congr fun X Y _ => by ring

/-- Both rays. -/
theorem wexp_swap_both (hf : WexpMem {-1, 0, 1} f) {K : ℕ} {A B : ℕ → ℝ → ℝ}
    (hA : ∀ T, Tendsto (fun Y => f (T - Y) Y - ∑ k ∈ Finset.range K, Y ^ k * A k T) atTop (𝓝 0))
    (hB : ∀ T, Tendsto (fun Y => f (T + Y) Y - ∑ k ∈ Finset.range K, Y ^ k * B k T) atTop (𝓝 0))
    (σ : Bool) : HasSwapDefect (wexpSide σ f)
      (-(∑ k ∈ Finset.range K, FP fun v => A k (log v) * log v ^ (k + 1) / (k + 1)) +
        -∑ k ∈ Finset.range K, FP fun v => B k (-log v) * log v ^ (k + 1) / (k + 1)) := by
  have h1 : WexpMem {0, 1} fun X Y => wexpCut X * f X Y :=
    .mul_decay_right wexpE_cut wexpCut_rate_right hf (by simp) fun m hm => by
      rcases hm with rfl | rfl | rfl <;> simp
  have h2 : WexpMem {-1, 0} fun X Y => (1 - wexpCut X) * f X Y := by
    refine .mul_decay_left ?_ wexpCut_rate_left hf (by simp) fun m hm => by
      rcases hm with rfl | rfl | rfl <;> simp
    have := (WexpE.const 1).add ((WexpE.const (-1)).mul wexpE_cut)
    simpa [sub_eq_add_neg] using this
  refine ((wexp_swap_pos h1 (fun T => (hA T).congr' ?_) σ).add
    (wexp_swap_neg h2 (fun T => (hB T).congr' ?_) σ)).congr fun x _ y _ => ?_
  · filter_upwards [eventually_ge_atTop T] with Y hY
    rw [wexpCut_of_nonpos (by linarith), one_mul]
  · filter_upwards [eventually_ge_atTop (1 - T)] with Y hY
    rw [wexpCut_of_one_le (by linarith), sub_zero, one_mul]
  · unfold wexpSide
    split_ifs <;> ring

/-- The profiles on the ray `X = T + Y` are of class E. -/
theorem wexp_profile_neg (hf : WexpMem {-1, 0, 1} f) {K : ℕ} {B : ℕ → ℝ → ℝ}
    (hB : ∀ T, Tendsto (fun Y => f (T + Y) Y - ∑ k ∈ Finset.range K, Y ^ k * B k T) atTop (𝓝 0))
    {k : ℕ} (hk : k < K) : ClassE fun v => B k (-log v) := by
  have h2 : WexpMem {-1, 0} fun X Y => (1 - wexpCut X) * f X Y := by
    refine .mul_decay_left ?_ wexpCut_rate_left hf (by simp) fun m hm => by
      rcases hm with rfl | rfl | rfl <;> simp
    have := (WexpE.const 1).add ((WexpE.const (-1)).mul wexpE_cut)
    simpa [sub_eq_add_neg] using this
  have h1 : WexpMem {0, 1} fun X Y => (1 - wexpCut (-X)) * f (-X) Y := h2.neg fun m hm => by
    rcases hm with rfl | rfl <;> simp
  refine wexp_profile_pos h1 (A := fun k T => B k (-T)) (fun T => ?_) hk
  refine (hB (-T)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 + T)] with Y hY
  rw [wexpCut_of_one_le (by linarith), sub_zero, one_mul, show -(T - Y) = -T + Y by ring]

/-- No rays, no defect. -/
theorem wexp_swap_flat (hf : WexpMem {0} f) (σ : Bool) : HasSwapDefect (wexpSide σ f) 0 := by
  simpa [hasFP_zero.fp_eq] using (hf.flat σ 0).hasSwapDefect

end QED.Polylog
