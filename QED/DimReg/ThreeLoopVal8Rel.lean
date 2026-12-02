/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopFace8Thm
public import QED.DimReg.ThreeLoopRelFar
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Transfer of regulated integral relations to the eight-variable face

Prove the relation in the strip where all shifted integrals converge, then
continue to the integer last exponent. Meromorphy in the line parameter and
the existence of the normalized limit transfer this relation to `val8`.
-/

public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.TwoLoopSESector (atRe eventually_list eventually_re_gt halfPlane
  zero_mem_halfPlane Irr eventuallyEq_nhdsNE_of_atRe meromorphicOn_list_sum analyticAt_poch)

namespace QED.DimReg.ThreeLoop

theorem snoc8_add_shZ (n σ : Fin 9 → ℤ) (l s : ℂ) :
    Fin.snoc (lineNu w8 (lbl8 n []) l) s + shZ σ =
      Fin.snoc (lineNu w8 (lbl8 (n + σ) []) l) (s + σ 8) := by
  funext i
  induction i using Fin.lastCases with
  | last => rfl
  | cast j =>
    simp only [Pi.add_apply, Fin.snoc_castSucc, lineNu, lbl8, List.getD_nil, shZ]
    push_cast
    ring

private theorem differentiable_snoc8 (ν : Fin 8 → ℂ) :
    Differentiable ℂ (fun s : ℂ => (Fin.snoc ν s : Fin 9 → ℂ)) := by
  have e : (fun s : ℂ => (Fin.snoc ν s : Fin 9 → ℂ)) =
      (fun s : ℂ => Function.update (Fin.snoc ν 0 : Fin 9 → ℂ) 8 s) := by
    funext s
    exact (show Function.update (Fin.snoc ν 0 : Fin 9 → ℂ) 8 s =
      Fin.snoc ν s from Fin.update_snoc_last _ _ _).symm
  rw [e]
  exact fun s => (hasFDerivAt_update (𝕜 := ℂ) (Fin.snoc ν 0 : Fin 9 → ℂ)
    (i := (8 : Fin 9)) s).differentiableAt

private theorem differentiable_snoc8_line (n : Fin 9 → ℤ) (a : ℂ) :
    Differentiable ℂ fun l => (Fin.snoc (lineNu w8 (lbl8 n []) l) a : Fin 9 → ℂ) := by
  refine differentiable_pi.2 fun k => ?_
  induction k using Fin.lastCases with
  | last => exact differentiable_const _
  | cast b =>
    simp only [Fin.snoc_castSucc]
    unfold lineNu
    fun_prop

private theorem snoc8_line_zero (n : Fin 9 → ℤ) :
    (Fin.snoc (lineNu w8 (lbl8 n []) 0) (n 8) : Fin 9 → ℂ) = fun k => (n k : ℂ) := by
  funext i
  induction i using Fin.lastCases with
  | last => rfl
  | cast b => simp [lineNu, lbl8, Fin.snoc_castSucc]

private theorem nearLast8_of_shifted {m : Fin 8 → ℤ} {d₀ l s : ℂ} {ν : Fin 9 → ℂ}
    {d : ℂ} (h1 : 1 < s.re) (h2 : s.re < 2)
    (h : Shifted (Fin.snoc (lineNu w8 m l) s) (lineD h8 d₀ l) ν d) :
    NearLast8 m d₀ 8 l ν d := by
  obtain ⟨hk, he⟩ := h
  have hb : ∀ k, ((Fin.snoc (lineNu w8 m l) s : Fin 9 → ℂ) k).re - 1 ≤ (ν k).re ∧
      (ν k).re ≤ ((Fin.snoc (lineNu w8 m l) s : Fin 9 → ℂ) k).re + 6 := by
    intro k
    obtain ⟨m, hm, hμ | hμ⟩ := hk k
    · have : (m : ℝ) ≤ 6 := by exact_mod_cast hm
      rw [hμ]; simp only [add_re, natCast_re]
      constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · have : (m : ℝ) ≤ 6 := by exact_mod_cast hm
      rw [hμ]; simp only [sub_re, add_re, natCast_re, one_re]
      constructor <;> linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have b8 := hb 8
  rw [snoc_nine_eight] at b8
  refine ⟨fun b => ?_, by linarith [b8.1], by linarith [b8.2], ?_⟩
  · have := hb (Fin.castSucc b)
    simp only [Fin.snoc_castSucc] at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · rcases he with rfl | rfl
    · simp
    · simp only [add_re, re_ofNat]; rw [abs_le]; constructor <;> norm_num

variable {β : Type*}

private theorem eventually_rel8_far (T : List β) (σ : β → Fin 9 → ℤ) (j : β → ℕ)
    (a : β → (Fin 9 → ℂ) → ℂ → ℂ) (B : ℕ)
    (hσ : ∀ t ∈ T, -1 ≤ σ t 8 ∧ σ t 8 ≤ B)
    (ha : ∀ t ∈ T, Differentiable ℂ fun p : (Fin 9 → ℂ) × ℂ => a t p.1 p.2)
    (hrel : ∀ (ν : Fin 9 → ℂ) (d : ℂ), 0 < d.re →
      (∀ μ e, Shifted ν d μ e → LPConvergent (fun x => lpPoly.eval x) μ e) →
      (T.map fun t => a t ν d * (normLP (ν + shZ (σ t)) (d + 2 * j t) *
        lpIntegral (fun x => lpPoly.eval x) (ν + shZ (σ t)) (d + 2 * j t))).sum = 0)
    (n : Fin 9 → ℤ) (hn8 : n 8 ≤ 0)
    (hz : ∀ t ∈ T, 0 < n 8 + σ t 8 → ∀ ν d, ν 8 = (n 8 : ℂ) → a t ν d = 0)
    (d₀ : ℂ) :
    ∀ᶠ l in atRe, (T.map fun t =>
      a t (Fin.snoc (lineNu w8 (lbl8 n []) l) (n 8)) (lineD h8 d₀ l) *
        Iline8 (n + σ t) (d₀ + 2 * j t) l).sum = 0 := by
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  filter_upwards [eventually_list T fun t =>
      eventually_lpIntegral_eq_contLast8 (n + σ t) (d₀ + 2 * j t) (B + 2),
    eventually_lpConvergent8 (lbl8 n []) d₀ 8,
    eventually_list T fun t =>
      eventually_differentiableOn_contLast8 (n + σ t) (d₀ + 2 * j t) (M := B + 4)
        (by positivity),
    eventually_list T fun t => eventually_norm_mul_contLast8 (n + σ t) (d₀ + 2 * j t),
    eventually_re_gt (|d₀.re| + 1)]
    with l hE hC hD hF hre
  set ν' := lineNu w8 (lbl8 n []) l
  set d := lineD h8 d₀ l
  set V : β → ℂ → ℂ := fun t s =>
    pfLast8 (lbl8 (n + σ t) []) (d₀ + 2 * j t) l (s + σ t 8) *
      contLast8 (n + σ t) (d₀ + 2 * j t) l (s + σ t 8) with hV
  set Φ : ℂ → ℂ := fun s => (T.map fun t => a t (Fin.snoc ν' s) d * V t s).sum
  have hσR : ∀ t ∈ T, (-1 : ℝ) ≤ σ t 8 ∧ (σ t 8 : ℝ) ≤ B := fun t ht => by
    obtain ⟨h1, h2⟩ := hσ t ht
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hn8' : (n 8 : ℝ) ≤ 0 := by exact_mod_cast hn8
  have hm8 : ∀ t, (((n + σ t) 8 : ℤ) : ℝ) = n 8 + σ t 8 := fun t => by simp
  have hdre : 0 < d.re := by
    have : d.re = d₀.re + 10 * l.re := by norm_num [d, lineD, ThreeLoop.h8]
    rw [this]
    linarith [neg_abs_le d₀.re, abs_nonneg d₀.re]
  have hca : ∀ t ∈ T, Differentiable ℂ fun s => a t (Fin.snoc ν' s) d :=
    fun t ht => (ha t ht).comp ((differentiable_snoc8 ν').prodMk (differentiable_const _))
  have hstrip : ∀ s : ℂ, 1 < s.re → s.re < 2 → Φ s = 0 := by
    intro s h1 h2
    have H := hrel (Fin.snoc ν' s) d hdre fun μ e hμ =>
      hC μ e (nearLast8_of_shifted h1 h2 hμ)
    rw [← H]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    congr 1
    have b8 := hσR t ht
    have hE' := hE t ht (s + σ t 8)
      (by rw [re_add_intCast]; linarith [b8.1]) (by rw [re_add_intCast]; linarith [b8.2])
    rw [show Fin.snoc ν' s + shZ (σ t) =
      Fin.snoc (lineNu w8 (lbl8 (n + σ t) []) l) (s + σ t 8) from snoc8_add_shZ _ _ _ _,
      show d + 2 * j t = lineD h8 (d₀ + 2 * j t) l by unfold d lineD; ring,
      normLP_snoc8, hV]
    dsimp only
    rw [← hE']
    ring
  have hzero : Φ (n 8) = 0 := by
    refine eqOn_zero_strip (f := Φ) (a := (n 8 : ℝ) - 1 / 2) (b := 3)
      (by linarith) (by norm_num) ?_ hstrip ?_
    · refine differentiableOn_list_sum' T fun t ht => ?_
      refine (hca t ht).differentiableOn.mul ?_
      have b8 := hσR t ht
      have hmaps : MapsTo (fun s : ℂ => s + (σ t 8 : ℂ))
          {s | (n 8 : ℝ) - 1 / 2 < s.re ∧ s.re < 3}
          {c | -(ord8 (n + σ t) : ℝ) - 1 / 2 < c.re ∧ c.re < B + 4} := by
        intro s hs
        simp only [mem_ofPred_eq, re_add_intCast] at hs ⊢
        have := neg_ord8_le (n + σ t)
        rw [hm8 t] at this
        constructor <;> linarith [hs.1, hs.2, b8.2]
      have hdiff : Differentiable ℂ (fun s : ℂ => s + (σ t 8 : ℂ)) :=
        differentiable_id.add (differentiable_const _)
      exact ((differentiable_pfLast8 _ _ l).comp hdiff).differentiableOn.mul
        ((hD t ht).comp hdiff.differentiableOn hmaps)
    · simp only [intCast_re]
      constructor <;> linarith
  rw [← hzero]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  set m := n + σ t
  by_cases hm : m 8 ≤ 0
  · congr 1
    have e8 : (n 8 : ℂ) + σ t 8 = ((m 8 : ℤ) : ℂ) := by simp [m]
    rw [hV]
    dsimp only
    rw [e8, intCast_eq_neg_ord8 hm]
    exact (hF t ht).symm
  · have h0 := hz t ht (lt_of_not_ge hm) (Fin.snoc ν' (n 8)) d (snoc_nine_eight _ _)
    rw [h0, zero_mul, zero_mul]

private theorem analyticAt_coef8 (n : Fin 9 → ℤ) (d₀ : ℂ) (j : ℕ) (β : List ℕ)
    (c : ℤ) (z : ℂ) : AnalyticAt ℂ (coef8 n d₀ j β c) z := by
  have hz : AnalyticAt ℂ (fun l => 2 * lineD h8 d₀ l - ∑ b : Fin 8, lineNu w8 (lbl8 n []) l b +
      (ord8 n : ℂ)) z := by
    unfold lineD lineNu
    fun_prop
  have hp : AnalyticAt ℂ (fun l => ∏ b : Fin 8, TwoLoopSESector.poch (lineNu w8 (lbl8 n []) l b)
      (β.getD b 0)) z :=
    Finset.analyticAt_fun_prod _ fun b _ => analyticAt_poch (by unfold lineNu; fun_prop) _
  unfold coef8
  exact (analyticAt_const.mul (analyticAt_poch hz _)).mul hp

/-- Meromorphy of the line integral continued to the face. -/
theorem meromorphicOn_Iline8 (n : Fin 9 → ℤ) (d₀ : ℂ) : MeromorphicOn (Iline8 n d₀) halfPlane :=
  meromorphicOn_list_sum (terms8 n) fun t _ z hz =>
    (analyticAt_coef8 n d₀ t.1 t.2.1 t.2.2 z).meromorphicAt.mul
      (F8.meromorphicOn_Iline (lbl8 n t.2.1) (d₀ + 2 * t.1) z hz)

/-- Transfer a finite relation of convergent normalized integrals to the face values. -/
theorem rel_val8 (T : List β) (σ : β → Fin 9 → ℤ) (j : β → ℕ)
    (a : β → (Fin 9 → ℂ) → ℂ → ℂ) (B : ℕ)
    (hσ : ∀ t ∈ T, -1 ≤ σ t 8 ∧ σ t 8 ≤ B)
    (ha : ∀ t ∈ T, Differentiable ℂ fun p : (Fin 9 → ℂ) × ℂ => a t p.1 p.2)
    (hrel : ∀ (ν : Fin 9 → ℂ) (d : ℂ), 0 < d.re →
      (∀ μ e, Shifted ν d μ e → LPConvergent (fun x => lpPoly.eval x) μ e) →
      (T.map fun t => a t ν d * (normLP (ν + shZ (σ t)) (d + 2 * j t) *
        lpIntegral (fun x => lpPoly.eval x) (ν + shZ (σ t)) (d + 2 * j t))).sum = 0)
    (n : Fin 9 → ℤ) (hn8 : n 8 ≤ 0)
    (hz : ∀ t ∈ T, 0 < n 8 + σ t 8 → ∀ ν d, ν 8 = (n 8 : ℂ) → a t ν d = 0)
    {d₀ : ℂ} (hd : Irr d₀) :
    (T.map fun t => a t (fun k => (n k : ℂ)) d₀ * val8 (n + σ t) (d₀ + 2 * j t)).sum = 0 := by
  have han : ∀ t ∈ T, ∀ z, AnalyticAt ℂ (fun l =>
      a t (Fin.snoc (lineNu w8 (lbl8 n []) l) (n 8)) (lineD h8 d₀ l)) z := fun t ht z =>
    ((ha t ht).comp ((differentiable_snoc8_line n _).prodMk
      (differentiable_lineD _ _))).analyticAt z
  have hm : MeromorphicOn (fun l => (T.map fun t =>
      a t (Fin.snoc (lineNu w8 (lbl8 n []) l) (n 8)) (lineD h8 d₀ l) *
        Iline8 (n + σ t) (d₀ + 2 * j t) l).sum) halfPlane :=
    meromorphicOn_list_sum _ fun t ht z hz =>
      (han t ht z).meromorphicAt.mul (meromorphicOn_Iline8 _ _ z hz)
  have h0 := eventuallyEq_nhdsNE_of_atRe hm (fun z _ => analyticAt_const.meromorphicAt)
    (eventually_rel8_far T σ j a B hσ ha hrel n hn8 hz d₀) zero_mem_halfPlane
  have hT := TwoLoopSESector.tendsto_list_sum T (f := fun t l =>
    a t (Fin.snoc (lineNu w8 (lbl8 n []) l) (n 8)) (lineD h8 d₀ l) *
      Iline8 (n + σ t) (d₀ + 2 * j t) l)
    (v := fun t => a t (Fin.snoc (lineNu w8 (lbl8 n []) 0) (n 8)) (lineD h8 d₀ 0) *
      val8 (n + σ t) (d₀ + 2 * j t)) fun t ht =>
    ((han t ht 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_Iline8 _ (irr_add_two_mul hd (j t)))
  have := tendsto_nhds_unique (hT.congr' h0) tendsto_const_nhds
  simpa only [snoc8_line_zero, lineD, mul_zero, add_zero] using this

end QED.DimReg.ThreeLoop
