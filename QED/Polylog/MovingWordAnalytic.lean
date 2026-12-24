/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordContinuous
public import QED.Polylog.MovingWordDeriv
public import QED.Polylog.RealAnalyticPrimitive
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Words with analytic letters are analytic

If every letter is analytic and positive, or identically zero, then `y ↦ mwordInf (w.map (c · y))`
and `y ↦ mword (w.map (c · y)) t` are real analytic, also where letters cross
(`mwordInf_analyticAt`, `mword_param_analyticAt`). At a crossing the logarithmic derivative of the
gap has a simple pole, and it multiplies the difference of two words that agree there.
-/

public section

open Filter Topology Set Real

namespace QED.Polylog

variable {ι : Type*} {c : ι → ℝ → ℝ} {o : ι} {w : List ι} {y₀ : ℝ}

/-- Logarithmic derivative of the difference of two letters, `0` where they agree. -/
noncomputable def anGap (c : ι → ℝ → ℝ) (i j : ι) (y : ℝ) : ℝ :=
  if c i y = c j y then 0 else (deriv (c i) y - deriv (c j) y) / (c i y - c j y)

theorem anGap_symm (i j : ι) (y : ℝ) : anGap c i j y = anGap c j i y := by
  unfold anGap
  by_cases h : c i y = c j y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ← neg_sub (deriv (c j) y), ← neg_sub (c j y),
      neg_div_neg_eq]

theorem anGap_self (i : ι) (y : ℝ) : anGap c i i y = 0 := ite_eq_left rfl

/-- The pole of a gap is removed by a factor that vanishes at the crossing. -/
theorem anGap_mul_analytic {i j : ι} (hi : AnalyticAt ℝ (c i) y₀) (hj : AnalyticAt ℝ (c j) y₀)
    {D : ℝ → ℝ} (hD : AnalyticAt ℝ D y₀) (h0 : c i y₀ = c j y₀ → D y₀ = 0) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H y₀ ∧ ∀ᶠ y in 𝓝[≠] y₀, anGap c i j y * D y = H y := by
  have hδ : AnalyticAt ℝ (fun y => c i y - c j y) y₀ := hi.sub hj
  by_cases hz : ∀ᶠ y in 𝓝 y₀, c i y - c j y = 0
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds] with y hy
    rw [anGap, ite_eq_left (sub_eq_zero.1 hy), zero_mul]
  obtain ⟨n, u, hu, hu0, he⟩ := hδ.exists_eventuallyEq_pow_smul_nonzero_iff.2 hz
  have hne := (hδ.eventually_eq_zero_or_eventually_ne_zero).resolve_left hz
  -- the derivative of the difference
  have hder : ∀ᶠ y in 𝓝 y₀, deriv (c i) y - deriv (c j) y =
      n * (y - y₀) ^ (n - 1) * u y + (y - y₀) ^ n * deriv u y := by
    filter_upwards [he.eventually_nhds, hi.eventually_analyticAt, hj.eventually_analyticAt,
      hu.eventually_analyticAt] with y h1 h2 h3 h4
    have h5 := (h2.differentiableAt.hasDerivAt.sub h3.differentiableAt.hasDerivAt)
    have h6 : HasDerivAt (fun z => (z - y₀) ^ n * u z)
        (n * (y - y₀) ^ (n - 1) * u y + (y - y₀) ^ n * deriv u y) y := by
      exact ((((hasDerivAt_id' y).sub_const y₀).fun_pow n).fun_mul
        h4.differentiableAt.hasDerivAt).congr_deriv (by simp)
    exact h5.unique (h6.congr_of_eventuallyEq h1)
  have hu1 := (hu.continuousAt.eventually_ne hu0).filter_mono (nhdsWithin_le_nhds (s := {y₀}ᶜ))
  -- write `n * D = (y - y₀) * E`
  obtain ⟨E, hE, hE'⟩ : ∃ E : ℝ → ℝ, AnalyticAt ℝ E y₀ ∧
      ∀ᶠ y in 𝓝 y₀, (n : ℝ) * D y = (y - y₀) * E y := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨fun _ => 0, analyticAt_const, by simp [hn]⟩
    · have h1 : D y₀ = 0 := h0 (by
        have := he.self_of_nhds
        rw [sub_self, zero_pow hn.ne', zero_smul] at this
        linarith)
      have h2 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt D y₀ := by
        rw [Nat.cast_one, Order.one_le_iff_ne_zero, Ne, hD.analyticOrderAt_eq_zero]
        exact not_not.2 h1
      obtain ⟨E, hE, h3⟩ := (natCast_le_analyticOrderAt hD).1 h2
      refine ⟨fun y => n * E y, analyticAt_const.mul hE, h3.mono fun y hy => ?_⟩
      rw [hy, pow_one, smul_eq_mul]
      ring
  refine ⟨fun y => E y + deriv u y / u y * D y, hE.add ((hu.deriv.div hu hu0).mul hD), ?_⟩
  filter_upwards [hne, hu1, he.filter_mono nhdsWithin_le_nhds,
    hder.filter_mono nhdsWithin_le_nhds, hE'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y h1 h2 h3 h4 h5 h6
  have h7 : y - y₀ ≠ 0 := sub_ne_zero.2 h6
  rw [anGap, ite_eq_right (sub_ne_zero.1 h1), h4, h3, smul_eq_mul]
  have h8 : (n : ℝ) * (y - y₀) ^ (n - 1) * (y - y₀) = n * (y - y₀) ^ n := by
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have h9 := pow_ne_zero n h7
  have h10 : E y = n * D y / (y - y₀) := by rw [h5]; field_simp
  rw [h10]
  have h11 : (n : ℝ) * (y - y₀) ^ (n - 1) = n * (y - y₀) ^ n / (y - y₀) := by
    rw [← h8]; field_simp
  rw [h11]
  field_simp

/-- Regrouping of the variation by the pairs of neighbours. -/
theorem mwordVar_cons_cons (g : ι → ι → ℝ) (F : List ι → ℝ) (p a : ι) (w : List ι) :
    mwordVar g o F (p :: a :: w) =
      g p a * (F (p :: w) - F (a :: w)) + mwordVar g o (fun u => F (p :: u)) (a :: w) := by
  simp only [mwordVar, mwordGapSum, List.headD_cons]
  ring

/-- A functional of words agrees where two neighbours cross. -/
@[expose] def SwapAt (c : ι → ℝ → ℝ) (y₀ : ℝ) (F : List ι → ℝ → ℝ) : Prop :=
  ∀ u v : List ι, u.map (c · y₀) = v.map (c · y₀) → F u y₀ = F v y₀

theorem mwordVar_analytic (hco : ∀ y, c o y = 0) {F : List ι → ℝ → ℝ}
    (hw : ∀ i ∈ w, i = o ∨ AnalyticAt ℝ (c i) y₀ ∧ 0 < c i y₀)
    (hF : ∀ u, u.Sublist w → u.length + 1 = w.length → AnalyticAt ℝ (F u) y₀)
    (hs : SwapAt c y₀ F) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H y₀ ∧
      ∀ᶠ y in 𝓝[≠] y₀, mwordVar (fun i j => anGap c i j y) o (F · y) w = H y := by
  have hoa : AnalyticAt ℝ (c o) y₀ := by
    rw [show c o = fun _ => 0 from funext hco]; exact analyticAt_const
  have han (i : ι) (hi : i ∈ w) : AnalyticAt ℝ (c i) y₀ :=
    (hw i hi).elim (fun h => h ▸ hoa) And.left
  induction w generalizing F with
  | nil => exact ⟨fun _ => 0, analyticAt_const, by simp [mwordVar]⟩
  | cons p w ih =>
    cases w with
    | nil =>
      rcases hw p List.mem_cons_self with rfl | hp
      · refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun y => ?_⟩
        simp [mwordVar, mwordGapSum, anGap_self]
      · obtain ⟨H, h1, h2⟩ := anGap_mul_analytic hp.1 hoa (D := fun y => -F [] y)
          (hF [] (List.nil_sublist _) rfl).neg fun h => by
            rw [hco] at h; exact absurd h hp.2.ne'
        refine ⟨H, h1, h2.mono fun y hy => ?_⟩
        rw [← hy]
        simp [mwordVar, mwordGapSum]
    | cons a w =>
      have h1 := hF (p :: w) ((List.sublist_cons_self a w).cons_cons p) (by simp)
      have h2 := hF (a :: w) (List.sublist_cons_self p _) (by simp)
      obtain ⟨H, h3, h4⟩ := anGap_mul_analytic (han p (by simp)) (han a (by simp))
        (D := fun y => F (p :: w) y - F (a :: w) y) (h1.sub h2) fun h =>
          sub_eq_zero.2 (hs _ _ (by simp [h]))
      obtain ⟨K, h5, h6⟩ := ih (F := fun u => F (p :: u))
        (fun i hi => hw i (List.mem_cons_of_mem _ hi))
        (fun u hu hl => hF (p :: u) (hu.cons_cons p) (by simpa using hl))
        (fun u v h => hs _ _ (by simp [h])) (fun i hi => han i (List.mem_cons_of_mem _ hi))
      refine ⟨fun y => H y + K y, h3.add h5, ?_⟩
      filter_upwards [h4, h6] with y h4 h6
      rw [mwordVar_cons_cons, h4, h6]

/-- A neighbourhood in which two letters agree everywhere or only at the point. -/
theorem anGap_nhds (hco : ∀ y, c o y = 0)
    (hw : ∀ i ∈ w, i = o ∨ AnalyticAt ℝ (c i) y₀ ∧ 0 < c i y₀) :
    ∃ U : Set ℝ, IsOpen U ∧ y₀ ∈ U ∧ (∀ i ∈ o :: w, ∀ y ∈ U, AnalyticAt ℝ (c i) y) ∧
      (∀ i ∈ w, i ≠ o → ∀ y ∈ U, 0 < c i y) ∧ ∀ i ∈ o :: w, ∀ j ∈ o :: w,
        (∀ y ∈ U, c i y = c j y) ∨ ∀ y ∈ U, y ≠ y₀ → c i y ≠ c j y := by
  classical
  have hoa (y : ℝ) : AnalyticAt ℝ (c o) y := by
    rw [show c o = fun _ => 0 from funext hco]; exact analyticAt_const
  have han : ∀ i ∈ o :: w, AnalyticAt ℝ (c i) y₀ := by
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hoa _
    · exact (hw i hi).elim (fun h => h ▸ hoa _) And.left
  have hfin (v : List ι) : {i | i ∈ v}.Finite := v.finite_toSet
  have h1 : ∀ᶠ y in 𝓝 y₀, ∀ i ∈ {i | i ∈ o :: w}, AnalyticAt ℝ (c i) y :=
    (eventually_all_finite (hfin _)).2 fun i hi => (han i hi).eventually_analyticAt
  have h2 : ∀ᶠ y in 𝓝 y₀, ∀ i ∈ {i | i ∈ w}, i ≠ o → 0 < c i y :=
    (eventually_all_finite (hfin _)).2 fun i hi => by
      by_cases hio : i = o
      · exact Eventually.of_forall fun y h => absurd hio h
      · have h := (hw i hi).resolve_left hio
        exact (h.1.continuousAt.eventually_const_lt h.2).mono fun y hy _ => hy
  have h3 : ∀ᶠ y in 𝓝 y₀, ∀ i ∈ {i | i ∈ o :: w}, ∀ j ∈ {j | j ∈ o :: w},
      if ∀ᶠ z in 𝓝 y₀, c i z - c j z = 0 then c i y = c j y else y ≠ y₀ → c i y ≠ c j y :=
    (eventually_all_finite (hfin _)).2 fun i hi => (eventually_all_finite (hfin _)).2 fun j hj => by
      split_ifs with h
      · exact h.mono fun y hy => sub_eq_zero.1 hy
      · exact (eventually_nhdsWithin_iff.1 ((((han i hi).sub
          (han j hj)).eventually_eq_zero_or_eventually_ne_zero).resolve_left h)).mono
            fun y hy hne => sub_ne_zero.1 (hy hne)
  obtain ⟨U, hU, hUo, hy⟩ := eventually_nhds_iff.1 (h1.and (h2.and h3))
  refine ⟨U, hUo, hy, fun i hi y hy => (hU y hy).1 i hi,
    fun i hi hio y hy => (hU y hy).2.1 i hi hio, fun i hi j hj => ?_⟩
  by_cases h : ∀ᶠ z in 𝓝 y₀, c i z - c j z = 0
  · exact .inl fun y hy => by have := (hU y hy).2.2 i hi j hj; rwa [ite_eq_left h] at this
  · exact .inr fun y hy => by have := (hU y hy).2.2 i hi j hj; rwa [ite_eq_right h] at this

/-- The conditions of the derivative theorems hold off the point. -/
theorem anGap_conditions {U : Set ℝ} (hUo : IsOpen U)
    (ha : ∀ i ∈ o :: w, ∀ y ∈ U, AnalyticAt ℝ (c i) y)
    (hg : ∀ i ∈ o :: w, ∀ j ∈ o :: w,
      (∀ y ∈ U, c i y = c j y) ∨ ∀ y ∈ U, y ≠ y₀ → c i y ≠ c j y) :
    (∀ i ∈ o :: w, ∀ j ∈ o :: w, ContinuousOn (anGap c i j) (U \ {y₀})) ∧
      ∀ y ∈ U \ {y₀}, List.IsChain (fun i j => anGap c i j y * (c i y - c j y) =
        deriv (c i) y - deriv (c j) y) (w ++ [o]) := by
  constructor
  · intro i hi j hj
    rcases hg i hi j hj with h | h
    · exact continuousOn_const.congr fun y hy => ite_eq_left (h y hy.1)
    · have h1 : ContinuousOn (fun y => (deriv (c i) y - deriv (c j) y) / (c i y - c j y))
          (U \ {y₀}) := fun y hy => ContinuousAt.continuousWithinAt
        (((ha i hi y hy.1).deriv.sub (ha j hj y hy.1).deriv).div
          ((ha i hi y hy.1).sub (ha j hj y hy.1)) (sub_ne_zero.2 (h y hy.1 hy.2))).continuousAt
      exact h1.congr fun y hy => ite_eq_right (h y hy.1 hy.2)
  · intro y hy
    refine (List.pairwise_of_forall_mem_list fun i hi j hj => ?_).isChain
    have hi' : i ∈ o :: w := by simpa [or_comm] using hi
    have hj' : j ∈ o :: w := by simpa [or_comm] using hj
    rcases hg i hi' j hj' with h | h
    · have h1 : c i =ᶠ[𝓝 y] c j := eventually_of_mem (hUo.mem_nhds hy.1) h
      rw [h y hy.1, h1.deriv_eq]
      simp
    · have h2 := sub_ne_zero.2 (h y hy.1 hy.2)
      rw [anGap, ite_eq_right (h y hy.1 hy.2), div_mul_cancel₀ _ h2]

/-- Core statement, with one distinguished letter `0`. -/
theorem mwordInf_analyticAt_aux (hco : ∀ y, c o y = 0)
    (hw : ∀ i ∈ w, i = o ∨ AnalyticAt ℝ (c i) y₀ ∧ 0 < c i y₀) :
    AnalyticAt ℝ (fun y => mwordInf (w.map (c · y))) y₀ := by
  induction hn : w.length generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.1 hn]
    exact analyticAt_const
  | succ n ih =>
    obtain ⟨H, h1, h2⟩ := mwordVar_analytic (F := fun u y => mwordInf (u.map (c · y))) hco hw
      (fun u hu hl => ih (fun i hi => hw i (hu.subset hi)) (by omega))
      fun u v h => congrArg mwordInf h
    obtain ⟨U, hUo, hyU, ha, hp, hg⟩ := anGap_nhds hco hw
    obtain ⟨h3, h4⟩ := anGap_conditions hUo ha hg
    refine analyticAt_of_deriv_punctured h1 (mwordInf_continuousAt hUo hyU fun i hi => ?_) ?_
    · by_cases hio : i = o
      · exact .inl fun y _ => hio ▸ hco y
      · exact .inr ⟨fun y hy => (ha i (List.mem_cons_of_mem _ hi) y
          hy).continuousAt.continuousWithinAt, hp i hi hio⟩
    · have hU' : IsOpen (U \ {y₀}) := hUo.sdiff isClosed_singleton
      filter_upwards [h2, eventually_nhdsWithin_iff.2 ((hUo.mem_nhds hyU |> fun h =>
        eventually_of_mem h fun y hy (hne : y ∈ ({y₀} : Set ℝ)ᶜ) =>
          (⟨hy, hne⟩ : y ∈ U \ {y₀})))] with y h2 hy
      rw [← h2]
      exact mwordInf_hasDerivAt (c' := fun i => deriv (c i)) (g := anGap c) hU'
        (fun y _ => hco y) (fun i hi hio y hy => hp i hi hio y hy.1)
        (fun i hi y hy => (ha i hi y hy.1).differentiableAt.hasDerivAt)
        (fun i hi y hy => (ha i hi y hy.1).deriv.continuousAt.continuousWithinAt) h3
        anGap_symm (anGap_self o) h4 hy

/-- The letters of a word near `y₀`: analytic and positive, or identically zero. -/
@[expose] def AnLetter (f : ℝ → ℝ) (y₀ : ℝ) : Prop :=
  (∀ᶠ y in 𝓝 y₀, f y = 0) ∨ AnalyticAt ℝ f y₀ ∧ 0 < f y₀

/-- Replace the vanishing letters by one letter `0`. -/
theorem anLetter_normal (hw : ∀ i ∈ w, AnLetter (c i) y₀) :
    ∃ v : List (Option ι), (∀ i ∈ v, i = none ∨
        AnalyticAt ℝ (fun y => i.elim 0 (c · y)) y₀ ∧ 0 < i.elim 0 (c · y₀)) ∧
      ∀ᶠ y in 𝓝 y₀, w.map (c · y) = v.map fun i => i.elim 0 (c · y) := by
  induction w with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a w ih =>
    obtain ⟨v, h1, h2⟩ := ih fun i hi => hw i (List.mem_cons_of_mem _ hi)
    rcases hw a List.mem_cons_self with h | h
    · refine ⟨none :: v, List.forall_mem_cons.2 ⟨.inl rfl, h1⟩, ?_⟩
      filter_upwards [h, h2] with y h h2
      simp [h, h2]
    · refine ⟨some a :: v, List.forall_mem_cons.2 ⟨.inr h, h1⟩, ?_⟩
      filter_upwards [h2] with y h2
      simp [h2]

/-- **The value at infinity of a word with analytic letters is analytic**, also at crossings. -/
theorem mwordInf_analyticAt (hw : ∀ i ∈ w, AnLetter (c i) y₀) :
    AnalyticAt ℝ (fun y => mwordInf (w.map (c · y))) y₀ := by
  obtain ⟨v, h1, h2⟩ := anLetter_normal hw
  refine (mwordInf_analyticAt_aux (c := fun i y => i.elim 0 (c · y)) (o := none)
    (fun _ => rfl) h1).congr (h2.mono fun y hy => ?_)
  simp only [hy]

/-- **A word is analytic in its argument.** -/
theorem mword_analyticAt {w : List ℝ} (hw : ∀ r ∈ w, 0 ≤ r) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (mword w) t := by
  induction w with
  | nil =>
    rw [show mword [] = fun _ => 1 from funext fun y => by simp [mword]]
    exact analyticAt_const
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    refine analyticAt_of_deriv_punctured (H := fun t => (t + a)⁻¹ * mword w t)
      (((analyticAt_id.add analyticAt_const).inv (add_pos_of_pos_of_nonneg ht ha).ne').mul
        (ih fun r hr => hw r (List.mem_cons_of_mem _ hr)))
      (mword_hasDerivAt hw ht).continuousAt ?_
    exact ((eventually_gt_nhds ht).mono fun x hx => mword_hasDerivAt hw hx).filter_mono
      nhdsWithin_le_nhds

end QED.Polylog

end
