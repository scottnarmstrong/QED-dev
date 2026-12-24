/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordRoots
public import QED.ThreeLoopE.SetEI1J3Dilog
import Mathlib.Tactic.FieldSimp

/-!
# Logarithms and dilogarithms of the `t` step as words glued at the roots

`L` is the increasing list of the positive roots and `mwordGlues 0 L` the words continued through
them.

* `h8_eq`: two functions with the same derivative outside the roots, that match at the roots and
  have the same regularized value at `0`, are equal.
* `h8_log_pos`, `h8_log_root`: logarithms of linear functions.
* `h8_dilog_root`: `dilogI (κ (u + ρ))` on both sides of the point `r` where the argument is `1`.
* `h8_dilog_inv`: `dilogI (-(ρ / u))`.
-/

@[expose] public section

open Set Filter Real Topology QED.Polylog
open QED.TwoLoop.UnitXClose (dilogI dilogKer)

namespace QED.ThreeLoopE

variable {L : List ℝ} {f g d : ℝ → ℝ} {c ρ r κ u : ℝ} {w : List ℝ}

/-! ### Uniqueness -/

/-- A function with derivative `0` on an interval that is free of roots is constant there. -/
theorem h8_const_Ioo {a b : ℝ} (h : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    ∃ k, ∀ x ∈ Ioo a b, f x = k := by
  rcases (Ioo a b).eq_empty_or_nonempty with e | ⟨y, hy⟩
  · exact ⟨0, by simp [e]⟩
  · exact ⟨f y, fun x hx => isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (h z hz).deriv) hx hy⟩

/-- Near every point the function is constant, on both sides with the same value. -/
theorem h8_near_const (hd : ∀ u > 0, u ∉ L → HasDerivAt f 0 u) (hm : ∀ r ∈ L, MwordMatch r f)
    {x : ℝ} (hx : 0 < x) : ∃ k, ∀ᶠ y in 𝓝[≠] x, f y = k := by
  have hfin : ∀ᶠ y in 𝓝[≠] x, y ∉ L := by
    have h : ({y | y ∈ L} \ {x}).Finite := L.finite_toSet.sdiff
    filter_upwards [nhdsWithin_le_nhds (h.isClosed.isOpen_compl.mem_nhds (by simp)),
      self_mem_nhdsWithin] with y h1 h2 h3
    exact h1 ⟨h3, h2⟩
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hfin.and (nhdsWithin_le_nhds (lt_mem_nhds hx)))
  have ball (y : ℝ) (h : |y - x| < δ) (hne : y ≠ x) : HasDerivAt f 0 y := by
    have := h1 ⟨by simpa [Real.dist_eq] using h, hne⟩
    exact hd y this.2 this.1
  obtain ⟨a, ha⟩ := h8_const_Ioo (f := f) (a := x - δ) (b := x) fun y hy =>
    ball y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hy.2.ne
  obtain ⟨b, hb⟩ := h8_const_Ioo (f := f) (a := x) (b := x + δ) fun y hy =>
    ball y (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hy.1.ne'
  have hab : a = b := by
    by_cases hxL : x ∈ L
    · obtain ⟨A, h2, h3⟩ := hm x hxL
      have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
      have e1 := (h2.congr (ev.mono fun ε h => hb (x + ε) ⟨by linarith [h.1], by linarith
        [h.2]⟩)).unique_zero (mwordReg_const _ b)
      have e2 := (h3.congr (ev.mono fun ε h => ha (x - ε) ⟨by linarith [h.2], by linarith
        [h.1]⟩)).unique_zero (mwordReg_const _ a)
      rw [← e1, ← e2]
    · have hc := (hd x hx hxL).continuousAt
      have e1 : f x = a := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith))
          fun y hy => (ha y hy).symm))
      have e2 : f x = b := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith))
          fun y hy => (hb y hy).symm))
      rw [← e1, e2]
  refine ⟨a, ?_⟩
  rw [← Iio_union_Ioi, nhdsWithin_union, eventually_sup]
  exact ⟨Filter.mem_of_superset (Ioo_mem_nhdsLT (by linarith)) fun y hy => ha y hy,
    Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith)) fun y hy => (hb y hy).trans hab.symm⟩

/-- **Uniqueness across the roots.** -/
theorem h8_eq (hf : ∀ u > 0, u ∉ L → HasDerivAt f (d u) u)
    (hg : ∀ u > 0, u ∉ L → HasDerivAt g (d u) u) (mf : ∀ r ∈ L, MwordMatch r f)
    (mg : ∀ r ∈ L, MwordMatch r g) (f0 : MwordReg (𝓝[>] 0) f c) (g0 : MwordReg (𝓝[>] 0) g c)
    (hu : 0 < u) (huL : u ∉ L) : f u = g u := by
  set Φ : ℝ → ℝ := fun x => f x - g x with hΦ
  have hd (x : ℝ) (hx : 0 < x) (hxL : x ∉ L) : HasDerivAt Φ 0 x :=
    ((hf x hx hxL).sub (hg x hx hxL)).congr_deriv (sub_self _)
  have H {x : ℝ} (hx : 0 < x) :=
    h8_near_const (f := Φ) hd (fun r hr => (mf r hr).sub (mg r hr)) hx
  set Ψ : ℝ → ℝ := fun x => limUnder (𝓝[≠] x) Φ with hΨ
  have lim {x k : ℝ} (h : ∀ᶠ y in 𝓝[≠] x, Φ y = k) : Ψ x = k :=
    Tendsto.limUnder_eq (tendsto_const_nhds.congr' (h.mono fun _ h => h.symm))
  have hΨd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt Ψ 0 x := by
    obtain ⟨k, hk⟩ := H hx
    refine (hasDerivAt_const x k).congr_of_eventuallyEq ?_
    have h1 := eventually_eventually_nhdsWithin.2 hk
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with y h2
    by_cases hy : y = x
    · exact hy ▸ lim hk
    · have h3 := h2 hy
      rw [isOpen_compl_singleton.nhdsWithin_eq hy] at h3
      exact lim (h3.filter_mono nhdsWithin_le_nhds)
  have hΨ' (x : ℝ) (hx : 0 < x) (hxL : x ∉ L) : Ψ x = Φ x :=
    ((hd x hx hxL).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hconst (x : ℝ) (hx : 0 < x) : Ψ x = Ψ u :=
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun z hz => (hΨd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hΨd z hz).deriv) hx hu
  have hfin : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∉ L := by
    have h : ({y | y ∈ L} \ {0}).Finite := L.finite_toSet.sdiff
    filter_upwards [nhdsWithin_le_nhds (h.isClosed.isOpen_compl.mem_nhds (by simp)),
      self_mem_nhdsWithin] with y h1 h2 h3
    exact h1 ⟨h3, ne_of_gt h2⟩
  have h0 : MwordReg (𝓝[>] 0) (fun _ => Ψ u) (c - c) := (f0.sub g0).congr (by
    filter_upwards [hfin, self_mem_nhdsWithin] with y h1 h2
    rw [hconst y h2 |>.symm, hΨ' y h2 h1])
  have := h0.unique_zero (mwordReg_const _ _)
  rw [hΨ' u hu huL, sub_self] at this
  exact sub_eq_zero.1 this.symm

/-! ### Glued words -/

/-- The letters allowed at the roots `L`. -/
def H8Let (L : List ℝ) (c : ℝ) : Prop := 0 ≤ c ∨ -c ∈ L

theorem h8_gluesP (hL : (0 :: L).Pairwise (· < ·)) (hw : ∀ c ∈ w, H8Let L c) :
    ∀ c ∈ w, GluesP 0 L c := fun c hc =>
  gluesP_of hL ((hw c hc).imp id fun h => ⟨_, h, by ring⟩)

theorem h8_glues_deriv (hL : (0 :: L).Pairwise (· < ·)) (hw : ∀ a ∈ c :: w, H8Let L a)
    (hu : 0 < u) (huL : u ∉ L) :
    HasDerivAt (mwordGlues 0 L (c :: w)) ((u + c)⁻¹ * mwordGlues 0 L w u) u :=
  (gluesCont hL).deriv c w (h8_gluesP hL hw) u hu fun h => huL (by simpa using gluesE_sub h)

theorem h8_glues_match (hL : (0 :: L).Pairwise (· < ·)) (hw : ∀ a ∈ w, H8Let L a) :
    ∀ r ∈ L, MwordMatch r (mwordGlues 0 L w) := fun r hr => by
  simpa using gluesMatch hL r hr w (h8_gluesP hL hw)

@[simp] theorem h8_glues_nil (hL : (0 :: L).Pairwise (· < ·)) (u : ℝ) :
    mwordGlues 0 L [] u = 1 := (gluesCont hL).nil u

theorem h8_glues_reg (hL : (0 :: L).Pairwise (· < ·)) (hw : ∀ a ∈ w, H8Let L a) :
    MwordReg (𝓝[>] 0) (mwordGlues 0 L w) (if w = [] then 1 else 0) := by
  refine MwordReg.congr ?_ ((gluesCont hL).near w (h8_gluesP hL hw)).symm
  cases L with
  | nil => exact mword_reg_zero fun a ha => (hw a ha).resolve_right (by simp)
  | cons b L =>
    refine mword_reg_zero_any (a := b) (List.rel_of_pairwise_cons hL List.mem_cons_self)
      fun a ha => (hw a ha).imp id fun h => ?_
    rcases List.mem_cons.1 h with h | h
    · linarith
    · linarith [List.rel_of_pairwise_cons hL.of_cons h]

/-- Without letters at the roots the glued word is the word. -/
theorem h8_glues_nonneg (hL : (0 :: L).Pairwise (· < ·)) (hw : ∀ a ∈ w, 0 ≤ a) (hu : 0 < u)
    (huL : u ∉ L) : mwordGlues 0 L w u = mword w u := by
  induction w generalizing u with
  | nil => simp [hL]
  | cons c w ih =>
    have hw' : ∀ a ∈ w, 0 ≤ a := fun a ha => hw a (List.mem_cons_of_mem _ ha)
    refine h8_eq (L := L) (c := 0) (d := fun u => (u + c)⁻¹ * mword w u) (fun x hx hxL => ?_)
      (fun x hx _ => mword_hasDerivAt hw hx) (h8_glues_match hL fun a ha => .inl (hw a ha))
      (fun r hr => mwordMatch_diff (mword_hasDerivAt hw
        (List.rel_of_pairwise_cons hL hr)).differentiableAt)
      (by simpa using h8_glues_reg hL fun a ha => .inl (hw a ha))
      (by simpa using mword_reg_zero hw) hu huL
    rw [← ih hw' hx hxL]
    exact h8_glues_deriv hL (fun a ha => .inl (hw a ha)) hx hxL

/-! ### Logarithms -/

theorem h8_log_pos (hL : (0 :: L).Pairwise (· < ·)) (hκ : κ ≠ 0) (hρ : 0 < ρ) (hu : 0 < u)
    (huL : u ∉ L) : log (κ * (u + ρ)) = log κ + log ρ + mwordGlues 0 L [ρ] u := by
  rw [h8_glues_nonneg hL (by simpa using hρ.le) hu huL, mword_singleton hρ hu,
    log_mul hκ (by positivity)]
  ring

/-- The one-letter word at a root. -/
theorem h8_log_root (hL : (0 :: L).Pairwise (· < ·)) (hr : r ∈ L) (hκ : κ ≠ 0) (hu : 0 < u)
    (huL : u ∉ L) : log (κ * (u - r)) = log κ + log r + mwordGlues 0 L [-r] u := by
  have hr0 : 0 < r := List.rel_of_pairwise_cons hL hr
  have hne (x : ℝ) (hx : x ∉ L) : x - r ≠ 0 := sub_ne_zero.2 fun h => hx (h ▸ hr)
  have hm (s : ℝ) (_ : s ∈ L) : MwordMatch s fun u => log (u - r) := by
    by_cases h : s = r
    · subst h
      exact ⟨0, (mwordReg_log _).congr (.of_forall fun ε => by simp),
        (mwordReg_log _).congr (.of_forall fun ε => by simp)⟩
    · exact mwordMatch_diff ((differentiableAt_id.sub_const r).log (sub_ne_zero.2 h))
  have h := h8_eq (L := L) (c := log r) (d := fun u => (u + -r)⁻¹)
    (f := fun u => log (u - r)) (g := fun u => log r + mwordGlues 0 L [-r] u)
    (fun x hx hxL => (((hasDerivAt_id x).sub_const r).log (hne x hxL)).congr_deriv
      (by simp [sub_eq_add_neg]))
    (fun x hx hxL => ((h8_glues_deriv hL (c := -r) (w := []) (by simpa [H8Let] using .inr hr) hx
      hxL).const_add _).congr_deriv (by simp [hL]))
    hm (fun s hs => (mwordMatch_const s _).add
      (h8_glues_match hL (w := [-r]) (by simpa [H8Let] using .inr hr) s hs))
    (by
      have := mwordReg_of_hasDerivAt (((hasDerivAt_id (0 : ℝ)).sub_const r).log (by simp [hr0.ne']))
      simpa using this)
    (by
      have := (mwordReg_const (𝓝[>] (0 : ℝ)) (log r)).add
        (h8_glues_reg hL (w := [-r]) (by simpa [H8Let] using .inr hr))
      simpa using this) hu huL
  rw [log_mul hκ (hne u huL), h]
  ring

/-! ### Dilogarithms -/

theorem h8_dilog_deriv {x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    HasDerivAt dilogI (-(log (1 - x) / x)) x := by
  simpa [dilogKer, h0] using i1J3_hasDerivAt_dilogI h1

/-- **The dilogarithm on both sides of the point where its argument is `1`.** The argument is
`κ (u + ρ)`, positive for `u > 0`, and equal to `1` at the root `r`. -/
theorem h8_dilog_root (hL : (0 :: L).Pairwise (· < ·)) (hr : r ∈ L) (hρ : 0 < ρ)
    (hκ : κ * (ρ + r) = 1) (hu : 0 < u) (huL : u ∉ L) : dilogI (κ * (u + ρ)) =
      dilogI (κ * ρ) - log (κ * r) * mwordGlues 0 L [ρ] u - mwordGlues 0 L [ρ, -r] u := by
  have hr0 : 0 < r := List.rel_of_pairwise_cons hL hr
  have hκ0 : 0 < κ := by
    by_contra h
    nlinarith
  have hx (x : ℝ) : 1 - κ * (x + ρ) = -κ * (x - r) := by linear_combination -hκ
  have hw1 : ∀ a ∈ [ρ], H8Let L a := by simpa [H8Let] using .inl hρ.le
  have hw2 : ∀ a ∈ [ρ, -r], H8Let L a := by simp [H8Let, hρ.le, hr]
  have harg (x : ℝ) : HasDerivAt (fun u => κ * (u + ρ)) κ x := by
    simpa using ((hasDerivAt_id x).add_const ρ).const_mul κ
  have hdiff (s : ℝ) (hs : 0 ≤ s) (h : s ≠ r) : HasDerivAt (fun u => dilogI (κ * (u + ρ)))
      (-(log (-κ * (s - r)) / (κ * (s + ρ))) * κ) s := by
    rw [← hx]
    refine (h8_dilog_deriv (by positivity) fun e => h ?_).comp s (harg s)
    have h1 := hx s
    rw [e, sub_self] at h1
    have := (mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 hκ0.ne')
    linarith
  refine h8_eq (L := L) (c := dilogI (κ * ρ)) (d := fun u => -(log (-κ * (u - r)) / (κ * (u + ρ)))
    * κ) (f := fun u => dilogI (κ * (u + ρ))) (g := fun u => dilogI (κ * ρ) - log (κ * r) *
      mwordGlues 0 L [ρ] u - mwordGlues 0 L [ρ, -r] u) (fun x h h' => hdiff x h.le fun e =>
        h' (e ▸ hr)) (fun x h h' => ?_) (fun s hs => ?_) (fun s hs => ?_) ?_ ?_ hu huL
  · refine (((h8_glues_deriv hL hw1 h h').const_mul _).const_sub _ |>.sub
      (h8_glues_deriv hL hw2 h h')).congr_deriv ?_
    rw [h8_log_root hL hr (neg_ne_zero.2 hκ0.ne') h h', log_neg_eq_log, log_mul hκ0.ne' hr0.ne',
      h8_glues_nil hL]
    field_simp
    ring
  · by_cases h : s = r
    · subst h
      -- reflection, since the argument is `1` at the root
      have h1 : MwordMatch s fun u => log (-κ * (u - s)) := by
        refine ⟨log κ + 0, ((mwordReg_const _ (log κ)).add (mwordReg_log _)).congr ?_,
          ((mwordReg_const _ (log κ)).add (mwordReg_log _)).congr ?_⟩ <;>
        filter_upwards [self_mem_nhdsWithin] with ε hε
        · rw [add_sub_cancel_left, neg_mul, log_neg_eq_log, log_mul hκ0.ne' (ne_of_gt hε)]
        · rw [show -κ * (s - ε - s) = κ * ε by ring, log_mul hκ0.ne' (ne_of_gt hε)]
      have h2 : MwordMatch s fun u => log (κ * (u + ρ)) :=
        mwordMatch_diff ((harg s).differentiableAt.log (by positivity))
      have h3 : MwordMatch s fun u => dilogI (-κ * (u - s)) := by
        refine mwordMatch_diff (DifferentiableAt.comp (g := dilogI) s ?_ (by fun_prop))
        rw [sub_self, mul_zero]
        exact (i1J3_hasDerivAt_dilogI zero_ne_one).differentiableAt
      -- the identity holds outside the root only, which is enough
      obtain ⟨A, a1, a2⟩ := ((mwordMatch_const s (π ^ 2 / 6)).sub (h1.mul h2)).sub h3
      have key (x : ℝ) (h4 : x ≠ s) (h5 : 0 < x) : π ^ 2 / 6 - log (-κ * (x - s)) *
          log (κ * (x + ρ)) - dilogI (-κ * (x - s)) = dilogI (κ * (x + ρ)) := by
        have h6 := i1J3_dilogI_reflection (x := -κ * (x - s))
          (mul_ne_zero (neg_ne_zero.2 hκ0.ne') (sub_ne_zero.2 h4)) (by
            rw [← hx]; have : 0 < κ * (x + ρ) := by positivity
            linarith)
        rw [← hx, sub_sub_cancel] at h6
        rw [← hx]
        linarith
      have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 s := Ioo_mem_nhdsGT hr0
      exact ⟨A, a1.congr (ev.mono fun ε h => key _ (lt_add_of_pos_right s h.1).ne'
          (by linarith [h.1])),
        a2.congr (ev.mono fun ε h => key _ (sub_lt_self s h.1).ne (by linarith [h.2]))⟩
    · exact mwordMatch_diff (hdiff s (List.rel_of_pairwise_cons hL hs).le h).differentiableAt
  · exact ((mwordMatch_const s _).sub ((mwordMatch_const s _).mul
      (h8_glues_match hL hw1 s hs))).sub (h8_glues_match hL hw2 s hs)
  · simpa using mwordReg_of_hasDerivAt (hdiff 0 le_rfl hr0.ne)
  · simpa using ((mwordReg_const _ (dilogI (κ * ρ))).sub ((h8_glues_reg hL hw1).const_mul
      (log (κ * r)))).sub (h8_glues_reg hL hw2)

/-- **The dilogarithm at `-(ρ / u)`**, without a root. -/
theorem h8_dilog_inv (hρ : 0 < ρ) (hu : 0 < u) : dilogI (-(ρ / u)) =
    -(π ^ 2 / 6) - log ρ ^ 2 / 2 + log ρ * mword [0] u - mword [0, 0] u + mword [0, ρ] u := by
  have w0 : ∀ a ∈ [(0 : ℝ)], 0 ≤ a := by simp
  have w00 : ∀ a ∈ [(0 : ℝ), 0], 0 ≤ a := by simp
  have wρ : ∀ a ∈ [(0 : ℝ), ρ], 0 ≤ a := by simp [hρ.le]
  have l0 (x : ℝ) : mword [0] x = log x := by simp [mword, mwordK, MwordZeros]
  refine h8_eq (L := []) (c := -(π ^ 2 / 6) - log ρ ^ 2 / 2) (d := fun u => (log (u + ρ) - log u)
    / u) (f := fun u => dilogI (-(ρ / u))) (g := fun u => -(π ^ 2 / 6) - log ρ ^ 2 / 2 + log ρ *
      mword [0] u - mword [0, 0] u + mword [0, ρ] u) (fun x hx _ => ?_) (fun x hx _ => ?_)
      (by simp) (by simp) ?_ ?_ hu (by simp)
  · have h1 : HasDerivAt (fun u => -(ρ / u)) (ρ / x ^ 2) x := by
      refine ((hasDerivAt_const x ρ).div (hasDerivAt_id x) hx.ne').neg.congr_deriv ?_
      simp only [id]
      ring
    have h2 : 0 < ρ / x := by positivity
    refine ((h8_dilog_deriv (x := -(ρ / x)) (neg_neg_of_pos h2).ne
      ((neg_neg_of_pos h2).trans one_pos).ne).comp x h1).congr_deriv ?_
    rw [show 1 - -(ρ / x) = (x + ρ) / x by field_simp; ring, log_div (by positivity) hx.ne']
    field_simp
  · refine ((((mword_hasDerivAt w0 hx).const_mul (log ρ)).const_add _ |>.sub
      (mword_hasDerivAt w00 hx)).add (mword_hasDerivAt wρ hx)).congr_deriv ?_
    rw [l0, mword_nil, mword_singleton hρ hx]
    field_simp
    ring
  · have hq : HasDerivAt (fun u => u / (u + ρ)) ((1 * (0 + ρ) - 0 * 1) / (0 + ρ) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).add_const ρ) (by simpa using hρ.ne')
    have a1 : MwordReg (𝓝[>] 0) (fun u => log (u + ρ)) (log ρ) := by
      simpa using mwordReg_of_hasDerivAt
        (((hasDerivAt_id (0 : ℝ)).add_const ρ).log (by simpa using hρ.ne'))
    have a2 := (mwordReg_log (𝓝[>] (0 : ℝ))).sub a1
    have a3 : MwordReg (𝓝[>] 0) (fun u => dilogI (u / (u + ρ))) 0 := by
      have h0 : HasDerivAt dilogI (-dilogKer 0) (0 / (0 + ρ)) := by
        rw [zero_div]; exact i1J3_hasDerivAt_dilogI zero_ne_one
      simpa [Function.comp_def] using mwordReg_of_hasDerivAt (h0.comp 0 hq)
    have a4 := ((((a2.pow 2).const_mul (-1 / 2)).sub (mwordReg_const _ (π ^ 2 / 6))).add
      (a2.mul ((mwordReg_const _ (log ρ)).sub a1))).add a3
    have e : -1 / 2 * (0 - log ρ) ^ 2 - π ^ 2 / 6 + (0 - log ρ) * (log ρ - log ρ) + 0 =
        -(π ^ 2 / 6) - log ρ ^ 2 / 2 := by ring
    rw [e] at a4
    refine a4.congr ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : 0 < x := hx
    have b0 : 0 < x / (x + ρ) := by positivity
    have b1 : x / (x + ρ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have b2 := i1J3_dilogI_landen b0
    have b3 := i1J3_dilogI_reflection b0.ne' b1
    have b4 : 1 - 1 / (x / (x + ρ)) = -(ρ / x) := by field_simp; ring
    have b5 : 1 - x / (x + ρ) = ρ / (x + ρ) := by field_simp; ring
    rw [b4] at b2
    rw [b5, log_div hρ.ne' (by positivity)] at b3
    rw [b5] at b2
    rw [log_div hx.ne' (by positivity)] at b2 b3
    linarith
  · simpa using (((mwordReg_const _ (-(π ^ 2 / 6) - log ρ ^ 2 / 2)).add
      ((mword_reg_zero w0).const_mul (log ρ))).sub (mword_reg_zero w00)).add (mword_reg_zero wρ)

end QED.ThreeLoopE

end
