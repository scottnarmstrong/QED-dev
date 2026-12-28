/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.HolExt
public import QED.DimReg.WeightPole

/-!
# Holomorphic extensions of the integrals of a family near `d = 4`

`A : Params F (l ×ˢ 𝓝 t₀)` are coefficients and dimensions that depend on `x = (d, t)`, with the
dimension `d` itself. If the coefficients have holomorphic extensions in `(d, t)`, then so have the
continued integrals, after multiplication by a power of `d - 4`:

* `Params.ext_lpIntegral`: the convergent integrals, by a dominated integral with complex
  coefficients;
* `Params.exists_ext_Jline`: all positive labels, by the facet relations;
* `Params.exists_ext_normJ`: the same with the Gamma factor.
-/

@[expose] public section

open Complex Filter Topology Asymptotics Set MeasureTheory
open QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.LineCont.FacetPole

namespace QED.DimReg.LineCont.WeightFamily.Params

variable {N : ℕ} {F : FacetFamily N} {l : Filter ℝ} {t₀ : ℝ} (A : Params F (l ×ˢ 𝓝 t₀))

/-- The polynomial with complex coefficients. -/
noncomputable def gC (F : FacetFamily N) (c : List ℕ × ℕ → ℂ) (z : Fin N → ℝ) : ℂ :=
  (F.G.map fun t => c t * (mono t.1 z : ℝ)).sum

theorem measurable_gC (F : FacetFamily N) (c : List ℕ × ℕ → ℂ) : Measurable (gC F c) := by
  have h : Continuous (gC F c) := by
    unfold gC
    refine continuous_list_sum _ fun t _ => continuous_const.mul (continuous_ofReal.comp ?_)
    exact continuous_finsetProd _ fun i _ => (continuous_apply i).pow _
  exact h.measurable

theorem le_re_gC {c : List ℕ × ℕ → ℂ} {δ : ℝ} (h : ∀ t ∈ F.G, δ * t.2 ≤ (c t).re)
    {z : Fin N → ℝ} (hz : z ∈ posOrthant N) : δ * F.g z ≤ (gC F c z).re := by
  have h1 : (gC F c z).re = (F.G.map fun t => (c t).re * mono t.1 z).sum := by
    unfold gC
    induction F.G with
    | nil => simp
    | cons t T ih => simp only [List.map_cons, List.sum_cons, add_re, re_mul_ofReal, ih]
  rw [h1, FacetFamily.g, NPoly.eval, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun t ht => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h t ht) (mono_pos hz _).le

theorem norm_gC_le {c : List ℕ × ℕ → ℂ} {C : ℝ} (h : ∀ t ∈ F.G, ‖c t‖ ≤ C * t.2)
    {z : Fin N → ℝ} (hz : z ∈ posOrthant N) : ‖gC F c z‖ ≤ C * F.g z := by
  have h1 : ∀ T : List (List ℕ × ℕ), (∀ t ∈ T, ‖c t‖ ≤ C * t.2) →
      ‖(T.map fun t => c t * (mono t.1 z : ℝ)).sum‖ ≤
        C * (T.map fun t => (t.2 : ℝ) * mono t.1 z).sum := fun T => by
    induction T with
    | nil => simp
    | cons t T ih =>
      intro hT
      simp only [List.map_cons, List.sum_cons, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun s hs =>
        hT s (List.mem_cons_of_mem _ hs)))
      rw [norm_mul, norm_real, Real.norm_of_nonneg (mono_pos hz _).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hT t List.mem_cons_self) (mono_pos hz _).le
  exact h1 _ h

/-- A complex power of a number in the right half plane. -/
theorem norm_cpow_le {w s : ℂ} (hw : w ≠ 0) (hs : |s.im| ≤ 1) :
    ‖w ^ s‖ ≤ ‖w‖ ^ s.re * Real.exp Real.pi := by
  rw [norm_cpow_of_ne_zero hw, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  refine (le_abs_self _).trans ?_
  rw [abs_neg, abs_mul]
  calc |w.arg| * |s.im| ≤ Real.pi * 1 :=
        mul_le_mul (abs_arg_le_pi w) hs (abs_nonneg _) Real.pi_pos.le
    _ = Real.pi := mul_one _

/-- The integral with complex coefficients. -/
noncomputable def lpC (F : FacetFamily N) (c : List ℕ × ℕ → ℂ × ℂ → ℂ) (n : Fin N → ℤ) (j : ℕ)
    (p : ℂ × ℂ) (z : Fin N → ℝ) : ℂ :=
  (∏ i, (z i : ℂ) ^ ((n i : ℂ) - 1)) * gC F (fun t => c t p) z ^ (-((p.1 + 2 * j) / 2))

/-- If all slacks at `d = 4` are positive, the integrals converge in an interval of real dimensions
around `4 + 2 j`. -/
theorem exists_convergent {n : Fin N → ℤ} {j : ℕ} (h : ∀ u ∈ F.U, 1 ≤ slack4 N u n j) :
    ∃ r > 0, ∀ e : ℝ, |e| ≤ 2 * r →
      LPConvergent F.g (fun i => (n i : ℂ)) ((4 + e : ℝ) + 2 * j) := by
  obtain ⟨r, hr, hs⟩ := LineCont.exists_small F.U (fun u => |((u.getD N 0 : ℤ) : ℝ)|)
    (fun u => (slack4 N u n j : ℝ)) (fun u _ => abs_nonneg _)
    (fun u hu => by have := h u hu; exact_mod_cast this)
  refine ⟨r, hr, fun e he => F.lpConvergent_of_slack fun u hu => ?_⟩
  rw [FacetFamily.slack_eq]
  have h1 := hs u hu
  have h2 := neg_abs_le ((u.getD N 0 : ℝ) * (e / 2))
  have h3 : |(u.getD N 0 : ℝ) * (e / 2)| ≤ r * |(u.getD N 0 : ℝ)| := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_div, abs_two]; linarith
  have h4 : ((slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((((4 + e : ℝ) : ℂ) - 4) / 2)).re =
      slack4 N u n j + (u.getD N 0 : ℝ) * (e / 2) := by
    rw [show ((slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((((4 + e : ℝ) : ℂ) - 4) / 2)) =
      ((slack4 N u n j + (u.getD N 0 : ℝ) * (e / 2) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  rw [h4]
  linarith

/-- **The convergent integrals with complex coefficients** are holomorphic near `(4, t₀)`. -/
theorem holNear_lpC {c : List ℕ × ℕ → ℂ × ℂ → ℂ} (hc : ∀ t ∈ F.G, HolNear (c t) t₀) {δ : ℝ}
    (hδ : 0 < δ) (hp : ∀ t ∈ F.G, δ ≤ (c t (4, t₀)).re) {n : Fin N → ℤ} {j : ℕ}
    (h : ∀ u ∈ F.U, 1 ≤ slack4 N u n j) :
    HolNear (fun p => ∫ z in posOrthant N, lpC F c n j p z) t₀ := by
  obtain ⟨r, hr, hconv⟩ := exists_convergent h
  have hm := hconv (-(2 * r)) (by rw [abs_neg, abs_of_pos (by linarith)])
  have hp' := hconv (2 * r) (by rw [abs_of_pos (by linarith)])
  let ν : Fin N → ℂ := fun i => (n i : ℂ)
  -- the ratios of the coefficients
  let C : ℝ := (F.G.map fun t => ‖c t (4, t₀)‖ + 1).sum
  have hC (t) (ht : t ∈ F.G) : ‖c t (4, t₀)‖ + 1 ≤ C := by
    refine List.single_le_sum (fun z hz => ?_) _ (List.mem_map.2 ⟨t, ht, rfl⟩)
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hz
    positivity
  have hC0 : 0 < C := by
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ F.ne_nil
    exact lt_of_lt_of_le (by positivity) (hC t ht)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ t ∈ F.G, t.2 ≤ M :=
    ⟨(F.G.map Prod.snd).sum, fun t ht => List.le_sum_of_mem (List.mem_map_of_mem ht)⟩
  let δ' : ℝ := δ / (2 * (M + 1))
  have hδ' : 0 < δ' := by positivity
  have hnear : ∀ᶠ p in 𝓝 ((4 : ℂ), (t₀ : ℂ)), ∀ t ∈ F.G,
      HolAt (c t) p ∧ δ' * t.2 ≤ (c t p).re ∧ ‖c t p‖ ≤ C * t.2 := by
    refine (eventually_all_finite F.G.finite_toSet).2 fun t ht => ?_
    have h1 := (hc t ht).cont
    have h2 := (continuous_re.continuousAt.comp h1).eventually_const_lt
      (show δ / 2 < (c t (4, t₀)).re from lt_of_lt_of_le (by linarith) (hp t ht))
    have h3 := h1.norm.eventually_lt_const (show ‖c t (4, t₀)‖ < C from
      lt_of_lt_of_le (lt_add_one _) (hC t ht))
    filter_upwards [hc t ht, h2, h3] with p h4 h5 h6
    have h7 : (1 : ℝ) ≤ t.2 := by exact_mod_cast F.coeff_pos t ht
    refine ⟨h4, le_trans ?_ h5.le, h6.le.trans (le_mul_of_one_le_right hC0.le h7)⟩
    have h8 : (t.2 : ℝ) ≤ M + 1 := by exact_mod_cast (hM t ht).trans (Nat.le_succ M)
    calc δ' * t.2 ≤ δ' * (M + 1) := mul_le_mul_of_nonneg_left h8 hδ'.le
      _ = δ / 2 := by simp only [δ']; field_simp
  -- the dimensions
  let q₁ : ℝ := -((4 + 2 * r + 2 * j) / 2)
  let q₂ : ℝ := -((4 - 2 * r + 2 * j) / 2)
  have hdim : ∀ᶠ p : ℂ × ℂ in 𝓝 ((4 : ℂ), (t₀ : ℂ)), |p.1.re - 4| < 2 * r ∧ |p.1.im| < 1 := by
    have h1 : ContinuousAt (fun p : ℂ × ℂ => |p.1.re - 4|) (4, (t₀ : ℂ)) := by fun_prop
    have h2 : ContinuousAt (fun p : ℂ × ℂ => |p.1.im|) (4, (t₀ : ℂ)) := by fun_prop
    exact (h1.eventually_lt_const (by simpa using hr)).and (h2.eventually_lt_const (by simp))
  let K : ℝ := ((δ' ^ q₁ + δ' ^ q₂) + (C ^ q₁ + C ^ q₂)) * Real.exp Real.pi
  let b (z : Fin N → ℝ) : ℝ := K * (‖lpIntegrand F.g ν ((4 + -(2 * r) : ℝ) + 2 * j) z‖ +
    ‖lpIntegrand F.g ν ((4 + 2 * r : ℝ) + 2 * j) z‖)
  refine HolNear.integral (measurableSet_posOrthant N) (g := b)
    ((hm.norm.add hp'.norm).const_mul K) (.of_forall fun p => ?_) ?_
  · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ((measurable_gC F _).pow_const _))
    exact Finset.measurable_prod _ fun i _ =>
      (measurable_ofReal.comp (measurable_pi_apply i)).pow_const _
  filter_upwards [hnear, hdim] with p h1 ⟨h2, h3⟩ z hz
  have hg := F.g_pos hz
  have hre := le_re_gC (fun t ht => (h1 t ht).2.1) hz
  have hno := norm_gC_le (fun t ht => (h1 t ht).2.2) hz
  have hre0 : 0 < (gC F (fun t => c t p) z).re := (mul_pos hδ' hg).trans_le hre
  have hne : gC F (fun t => c t p) z ≠ 0 := fun h => by simp [h] at hre0
  constructor
  · set s : ℂ := -((p.1 + 2 * j) / 2) with hs
    have hs1 : s.re = -((p.1.re + 2 * j) / 2) := by simp [hs]
    have hs2 : s.im = -(p.1.im / 2) := by simp [hs]
    have h4 : |s.im| ≤ 1 := by
      rw [hs2, abs_neg, abs_div, abs_two]
      linarith
    have h5 := abs_lt.1 h2
    have h6 : q₁ ≤ s.re := by simp only [q₁, hs1]; linarith
    have h7 : s.re ≤ q₂ := by simp only [q₂, hs1]; linarith
    have h8 : ‖gC F (fun t => c t p) z ^ s‖ ≤ K * (F.g z ^ q₁ + F.g z ^ q₂) := by
      refine (norm_cpow_le hne h4).trans ?_
      have h9 := rpow_le hg hδ' (hre.trans (re_le_norm _)) hno s.re
      have h10 := add_le_add (rpow_le_add hδ' h6 h7) (rpow_le_add hC0 h6 h7)
      have h11 := rpow_le_add hg h6 h7
      have h12 : 0 ≤ F.g z ^ s.re := Real.rpow_nonneg hg.le _
      have h13 := h9.trans (mul_le_mul h10 h11 h12 (by positivity))
      refine (mul_le_mul_of_nonneg_right h13 (Real.exp_pos _).le).trans_eq ?_
      simp only [K]
      ring
    simp only [lpC, b]
    rw [norm_mul, norm_lpIntegrand _ _ _ hz hg, norm_lpIntegrand _ _ _ hz hg, ← mul_add,
      mul_left_comm, norm_prod]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
      (h8.trans_eq ?_) (norm_nonneg _)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mem_posOrthant.1 hz i).le _)
    · rw [norm_cpow_eq_rpow_re_of_pos (mem_posOrthant.1 hz i), sub_re, one_re]
    · rw [add_comm (F.g z ^ q₁)]
      congr 3 <;> simp [q₁, q₂, sub_eq_add_neg]
  · refine (HolAt.const (∏ i, (z i : ℂ) ^ ((n i : ℂ) - 1))).mul (HolAt.cpow ?_ ?_ ?_)
    · exact HolAt.list_sum _ fun t ht => (h1 t ht).1.mul (.const _)
    · exact .of_left (f := fun d => -((d + 2 * j) / 2)) (by fun_prop)
    · exact Complex.mem_slitPlane_iff.2 (.inl hre0)

variable [l.NeBot] {A}

/-- **The convergent integrals of the family** have a holomorphic extension. -/
theorem ext_lpIntegral (hl : l ≤ 𝓝 4) (hy : ∀ x, A.y x = x.1)
    (hc : ∀ t ∈ F.G, Ext l t₀ 0 fun x => (A.c x t.1 : ℂ)) {n : Fin N → ℤ} {j : ℕ}
    (h : ∀ u ∈ F.U, 1 ≤ slack4 N u n j) :
    Ext l t₀ 0 fun x => lpIntegral (A.fam x).g (fun i => (n i : ℂ)) (A.y x + 2 * j) := by
  choose! c hc1 hc2 using hc
  have hc2 : ∀ᶠ x in l ×ˢ 𝓝 t₀, ∀ t ∈ F.G, (A.c x t.1 : ℂ) = c t (HolNear.cpt x) :=
    (eventually_all_finite F.G.finite_toSet).2 fun t ht =>
      (hc2 t ht).mono fun x h => by rw [← h, pow_zero, one_mul]
  have hp (t) (ht : t ∈ F.G) : A.δ ≤ (c t (4, t₀)).re := by
    have h1 : Tendsto (fun x : ℝ × ℝ => (A.c x t.1 : ℂ)) (l ×ˢ 𝓝 t₀) (𝓝 (c t (4, t₀))) :=
      Ext.tendsto hl (hc1 t ht) (hc2.mono fun x h => h t ht)
    have h2 := (continuous_re.tendsto _).comp h1
    refine ge_of_tendsto h2 (A.lower.mono fun x hx => le_trans ?_ (hx t ht))
    exact le_mul_of_one_le_right A.δ_pos.le (by exact_mod_cast F.coeff_pos t ht)
  refine .of_hol (holNear_lpC hc1 A.δ_pos hp h) (hc2.mono fun x hx => ?_)
  refine setIntegral_congr_fun (measurableSet_posOrthant N) fun z _ => ?_
  have h1 : gC F (fun t => c t (HolNear.cpt x)) z = ((A.fam x).g z : ℂ) := by
    have h2 : ∀ T : List (List ℕ × ℕ), (∀ t ∈ T, t ∈ F.G) →
        (T.map fun t => c t (HolNear.cpt x) * (mono t.1 z : ℝ)).sum =
          (((T.map fun t => A.c x t.1 * mono t.1 z).sum : ℝ) : ℂ) := fun T => by
      induction T with
      | nil => simp
      | cons t T ih =>
        intro hT
        simp only [List.map_cons, List.sum_cons, ofReal_add, ofReal_mul]
        rw [ih fun s hs => hT s (List.mem_cons_of_mem _ hs), hx t (hT t List.mem_cons_self)]
    exact h2 F.G fun _ h => h
  simp only [lpC, lpIntegrand, h1, hy]
  rfl

/-- **All positive labels of a family** have holomorphic extensions after multiplication by a power
of `d - 4`. -/
theorem exists_ext_Jline (hl : l ≤ 𝓝 4) (hy : ∀ x, A.y x = x.1)
    (hc : ∀ t ∈ F.G, Ext l t₀ 0 fun x => (A.c x t.1 : ℂ)) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i)
    (j : ℕ) : ∃ m, Ext l t₀ m fun x => (A.fam x).Jline n (A.y x + 2 * j) 0 := by
  have hUA : ∀ u ∈ F.U, ∀ t ∈ F.G, 0 ≤ rowNat N u t.1 := fun u hu t ht => F.valid u hu t ht
  induction hm : defect F.U n j using Nat.strong_induction_on generalizing n j with
  | _ m ih =>
  by_cases hall : ∀ u ∈ F.U, 1 ≤ slack4 N u n j
  · refine ⟨0, (ext_lpIntegral hl hy hc hall).congr ?_⟩
    have hpos : ∀ᶠ d in 𝓝 (4 : ℂ), ∀ u ∈ F.U,
        0 < (slack u (fun i => (n i : ℂ)) (d + 2 * j)).re := by
      refine (eventually_all_finite F.U.finite_toSet).2 fun u hu => ?_
      have hs : Continuous fun d : ℂ => (slack u (fun i => (n i : ℂ)) (d + 2 * j)).re := by
        unfold slack; fun_prop
      refine hs.continuousAt.eventually_const_lt ?_
      have := hall u hu
      beta_reduce
      rw [FacetFamily.slack_eq]
      simp only [sub_self, zero_div, mul_zero, add_zero, intCast_re]
      exact_mod_cast this
    filter_upwards [A.tendsto.eventually hpos, A.irr] with x hx hi
    rw [(A.fam x).Jline_zero_eq_lpIntegral hn (FacetFamily.irr_add j hi)
      ((A.fam x).lpConvergent (F.lpConvergent_of_slack hx))]
  push Not at hall
  obtain ⟨u, hu, hs⟩ := hall
  have hs : slack4 N u n j ≤ 0 := by omega
  -- the terms of the relation
  have hterm : ∀ t ∈ F.G, ∃ m, Ext l t₀ m fun x => (rowNat N u t.1 : ℂ) * (A.c x t.1 : ℂ) *
      (A.fam x).Jline (raise n t.1) (A.y x + 2 * (j + 1 : ℕ)) 0 := fun t ht => by
    by_cases hz : rowNat N u t.1 = 0
    · refine ⟨0, ?_⟩
      simpa only [hz, Int.cast_zero, zero_mul] using Ext.zero
    have h2 := hUA u hu t ht
    obtain ⟨m', h3⟩ := ih _ (hm ▸ defect_lt (fun w hw => hUA w hw t ht) hu hs (by omega))
      (n := raise n t.1) (fun i => by
        have := hn i
        simp only [raise]
        omega) (j + 1) rfl
    exact ⟨m', ((Ext.const _).mul_left (hc t ht)).mul_left h3⟩
  choose! e he using hterm
  let M : ℕ := (F.G.map e).sum
  have hM (t) (ht : t ∈ F.G) : e t ≤ M := List.le_sum_of_mem (List.mem_map_of_mem ht)
  have h1 : Ext l t₀ M fun x => (A.y x + 2 * j) / 2 * (F.G.map fun t =>
      (rowNat N u t.1 : ℂ) * (A.c x t.1 : ℂ) *
        (A.fam x).Jline (raise n t.1) (A.y x + 2 * (j + 1 : ℕ)) 0).sum := by
    refine Ext.mul_left ?_ (Ext.list_sum _ fun t ht => (he t ht).mono (hM t ht))
    simp only [hy]
    exact .left (g := fun d => (d + 2 * j) / 2) (.of_forall fun _ => by fun_prop)
  refine ⟨M + 1, Ext.of_slack (e := slack4 N u n j) (c := u.getD N 0) ?_ ?_ h1 hl⟩
  · by_cases h2 : slack4 N u n j = 0
    · right
      intro h0
      obtain ⟨h3, i, hi⟩ := F.zero_row u hu h0
      rw [slack4, h0, zero_mul, add_zero] at h2
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (h3 i) (zero_le_one.trans (hn i))).1 h2 i (Finset.mem_univ i)
      have h5 := hn i
      rcases mul_eq_zero.1 h4 with h6 | h6 <;> omega
    · exact .inl h2
  · filter_upwards [A.irr] with x hi
    have hrel := (A.fam x).slack_mul_Jline_zero u hn (FacetFamily.irr_add j hi)
    change _ = _ * (F.G.map fun t => (rowNat N u t.1 : ℂ) * (A.c x t.1 : ℂ) * _).sum at hrel
    rw [FacetFamily.slack_eq, hy] at hrel
    rw [hy, hrel]
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun t _ => ?_))
    congr 2
    push_cast
    ring

/-- The same with the Gamma factor. -/
theorem exists_ext_normJ (hl : l ≤ 𝓝 4) (hy : ∀ x, A.y x = x.1)
    (hc : ∀ t ∈ F.G, Ext l t₀ 0 fun x => (A.c x t.1 : ℂ)) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i)
    (j : ℕ) : ∃ m, Ext l t₀ m (A.normJ n j) := by
  obtain ⟨m, h⟩ := exists_ext_Jline hl hy hc hn j
  refine ⟨m, Ext.mul_left ?_ h⟩
  simp only [hy]
  refine .left (g := fun d => (Gamma (F.topS n j d))⁻¹) (.of_forall fun d => ?_)
  have h1 : Differentiable ℂ (F.topS n j) := by unfold FacetFamily.topS; fun_prop
  exact (differentiable_one_div_Gamma (F.topS n j d)).comp d (h1 d)

end QED.DimReg.LineCont.WeightFamily.Params

end
