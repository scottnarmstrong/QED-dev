/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordAnalytic
public import QED.Polylog.PVGlue
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Analytic words at a moving finite argument, and continuation

`mword_param_analyticAt`: `y ↦ mword (L.map (· y)) (t y)` is analytic if the letters are analytic
and positive (or identically zero) and `t` is analytic and positive. The value at `t` is a sum of
products of words at infinity in the letters `c / (t + c)` and `1`.
`eq_of_eq_box`: two functions on the quadrant, analytic in each variable, that agree on a box
agree everywhere.
-/

public section

open Filter Topology Set Real

namespace QED.Polylog

variable {L : List (ℝ → ℝ)} {f t : ℝ → ℝ} {y₀ : ℝ}

theorem anLetter_one : AnLetter (fun _ => 1) y₀ := .inr ⟨analyticAt_const, one_pos⟩

theorem anLetter_zero : AnLetter (fun _ => 0) y₀ := .inl (Eventually.of_forall fun _ => rfl)

theorem AnLetter.nonneg (h : AnLetter f y₀) : ∀ᶠ y in 𝓝 y₀, 0 ≤ f y :=
  h.elim (fun h => h.mono fun _ e => e.ge) fun h =>
    (h.1.continuousAt.eventually_const_lt h.2).mono fun _ e => e.le

theorem AnLetter.quot (h : AnLetter f y₀) (ht : AnalyticAt ℝ t y₀) (h0 : 0 < t y₀) :
    AnLetter (fun y => f y / (t y + f y)) y₀ :=
  h.imp (fun h => h.mono fun y e => by simp [e]) fun h =>
    ⟨h.1.div (ht.add h.1) (add_pos h0 h.2).ne', div_pos h.2 (add_pos h0 h.2)⟩

theorem mwordVal_analyticAt (hL : ∀ f ∈ L, AnLetter f y₀) (ht : AnalyticAt ℝ t y₀) (h0 : 0 < t y₀)
    (v : List (ℝ → ℝ)) (hv : ∀ f ∈ v, AnLetter f y₀) :
    AnalyticAt ℝ (fun y => mwordComb (mwordMoebV (t y) (L.map (· y)))
      fun u => mwordInf (v.map (· y) ++ u)) y₀ := by
  induction L generalizing v with
  | nil =>
    simp only [List.map_nil, mwordMoebV, mwordComb, List.map_cons, List.sum_cons, List.sum_nil,
      List.append_nil, Int.cast_one, one_mul, add_zero]
    exact mwordInf_analyticAt (c := fun (f : ℝ → ℝ) y => f y) hv
  | cons f L ih =>
    have hf := hL f List.mem_cons_self
    have ih := ih fun g hg => hL g (List.mem_cons_of_mem _ hg)
    have happ {q : ℝ → ℝ} (hq : AnLetter q y₀) : ∀ f ∈ v ++ [q], AnLetter f y₀ := fun g hg =>
      (List.mem_append.1 hg).elim (hv g) fun h => List.mem_singleton.1 h ▸ hq
    refine ((ih _ (happ (hf.quot ht h0))).sub (ih _ (happ anLetter_one))).congr ?_
    filter_upwards [hf.nonneg, ht.continuousAt.eventually_const_lt h0] with y h1 h2
    rw [List.map_cons, mwordMoebV_cons, ite_eq_right (by positivity)]
    simp

theorem mwordTan_analyticAt (hL : ∀ f ∈ L, AnLetter f y₀) (ht : AnalyticAt ℝ t y₀)
    (h0 : 0 < t y₀) : AnalyticAt ℝ (fun y => mwordTan (t y) (L.map (· y))) y₀ := by
  by_cases h : ∀ f ∈ L, ∀ᶠ y in 𝓝 y₀, f y = 0
  · refine (((ht.log h0).pow L.length).div (analyticAt_const (v := (L.length.factorial : ℝ)))
      (by positivity)).congr ?_
    filter_upwards [(eventually_all_finite L.finite_toSet).2 h] with y hy
    have hz : MwordZeros 0 (L.map (· y)) := fun r hr => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hr
      exact hy f hf
    rw [mwordTan, ite_eq_left hz, List.length_map]
    rfl
  · obtain ⟨f, h⟩ := not_forall.1 h
    obtain ⟨hf, h⟩ := Classical.not_imp.1 h
    have h1 := (hL f hf).resolve_left h
    refine (analyticAt_const (v := (0 : ℝ))).congr ?_
    filter_upwards [h1.1.continuousAt.eventually_const_lt h1.2] with y hy
    rw [mwordTan, ite_eq_right fun h2 => hy.ne' (h2 _ (List.mem_map_of_mem hf))]

theorem mwordConv_analyticAt {A B : ℝ → List ℝ → ℝ}
    (h : ∀ u v, u ++ v = L → AnalyticAt ℝ (fun y => A y (u.map (· y))) y₀ ∧
      AnalyticAt ℝ (fun y => B y (v.map (· y))) y₀) :
    AnalyticAt ℝ (fun y => mwordConv (A y) (B y) (L.map (· y))) y₀ := by
  induction L generalizing A with
  | nil => exact (h [] [] rfl).1.mul (h [] [] rfl).2
  | cons f L ih =>
    refine ((h [] _ rfl).1.mul (h [] _ rfl).2).add (ih (A := fun y u => A y (f y :: u))
      fun u v huv => ⟨?_, (h (f :: u) v (by rw [← huv]; rfl)).2⟩)
    exact (h (f :: u) v (by rw [← huv]; rfl)).1

/-- **A word at a finite argument is analytic**, with moving letters and moving argument. -/
theorem mword_param_analyticAt (hL : ∀ f ∈ L, AnLetter f y₀) (ht : AnalyticAt ℝ t y₀)
    (h0 : 0 < t y₀) : AnalyticAt ℝ (fun y => mword (L.map (· y)) (t y)) y₀ := by
  have h1 := mwordConv_analyticAt (L := L) (y₀ := y₀) (A := fun y => mwordVal (t y))
    (B := fun y => mwordTan (t y)) fun u v huv =>
      ⟨mwordVal_analyticAt (L := u)
          (fun f hf => hL f (huv ▸ List.mem_append_left _ hf)) ht h0 [] (by simp),
        mwordTan_analyticAt (fun f hf => hL f (huv ▸ List.mem_append_right _ hf)) ht h0⟩
  refine h1.congr ?_
  filter_upwards [(eventually_all_finite L.finite_toSet).2 fun f hf => (hL f hf).nonneg,
    ht.continuousAt.eventually_const_lt h0] with y h2 h3
  have h4 : ∀ r ∈ L.map (· y), 0 ≤ r := fun r hr => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hr
    exact h2 f hf
  rw [← mwordAt_of_nonneg h3 h4, mwordAt_of_head fun h => by
    linarith [h4 _ (List.mem_of_mem_head? h)]]
  rfl

/-- **Continuation from a box to the quadrant**, one variable at a time. -/
theorem eq_of_eq_box {F G : ℝ → ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF1 : ∀ s > 0, ∀ g > 0, AnalyticAt ℝ (F · g) s) (hF2 : ∀ s > 0, ∀ g > 0, AnalyticAt ℝ (F s) g)
    (hG1 : ∀ s > 0, ∀ g > 0, AnalyticAt ℝ (G · g) s) (hG2 : ∀ s > 0, ∀ g > 0, AnalyticAt ℝ (G s) g)
    (h : ∀ s ∈ Ioo 0 a, ∀ g ∈ Ioo 0 b, F s g = G s g) {s g : ℝ} (hs : 0 < s) (hg : 0 < g) :
    F s g = G s g := by
  have key {f k : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : ∀ x > 0, AnalyticAt ℝ f x)
      (hk : ∀ x > 0, AnalyticAt ℝ k x) (e : ∀ x ∈ Ioo 0 c, f x = k x) {x : ℝ} (hx : 0 < x) :
      f x = k x :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Ioi 0) (z₀ := c / 2) hf hk
      isPreconnected_Ioi (half_pos hc)
      (eventually_of_mem (Ioo_mem_nhds (half_pos hc) (half_lt_self hc)) e) hx
  exact key hb (hF2 s hs) (hG2 s hs) (fun g' hg' => key ha (fun x hx => hF1 x hx g' hg'.1)
    (fun x hx => hG1 x hx g' hg'.1) (fun x hx => h x hx g' hg') hs) hg

end QED.Polylog

end
