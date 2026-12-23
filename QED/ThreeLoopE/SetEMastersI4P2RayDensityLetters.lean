/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4P2RayDensityTrilog
import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteAnalytic

/-!
# Set (e), master I₄: polylogarithms of letter monomials as words

An alphabet of logarithmic kernels comes with normalized letter
functions: the base letter is the coordinate, and every other letter
equals one at zero. A monomial in the letters has a word expansion for
its logarithm, dilogarithm and real trilogarithm as soon as the
logarithm of its complement has one.
-/

@[expose] public section

open Set Real Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- Logarithmic kernels on the unit interval and their normalized letter functions. -/
structure I4P2Alphabet {α : Type*} (K : α → ℝ → ℝ) (z : α) (g : α → ℝ → ℝ) : Prop where
  base : ∀ t, K z t = t⁻¹
  cont : ∀ a, ContinuousOn (K a) (Ioo 0 1)
  bound : ∀ a ≠ z, ∀ b : ℝ, b < 1 → ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) b, |K a t| ≤ M
  letter_base : ∀ t, g z t = t
  letter_zero : ∀ a ≠ z, g a 0 = 1
  letter_ne : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, g a t ≠ 0
  letter_deriv : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (g a) (g a t * K a t) t
  letter_diff : ∀ a, DifferentiableAt ℝ (g a) 0

variable {α : Type*} [DecidableEq α]

/-- Value of a finite combination of words. -/
noncomputable def i4P2WordValue (K : α → ℝ → ℝ) (z : α) (S : I4ReciprocalSum α) (t : ℝ) : ℝ :=
  (S.map fun q => q.1 * i4OuterWord K z q.2 t).sum

/-- A letter monomial with a constant factor. -/
noncomputable def i4P2Monomial (g : α → ℝ → ℝ) (v : ℝ) (u : List (ℤ × α)) (t : ℝ) : ℝ :=
  v * (u.map fun q => g q.2 t ^ q.1).prod

/-- The exponent of the base letter. -/
def i4P2BaseOrder (z : α) (u : List (ℤ × α)) : ℤ :=
  (u.map fun q => if q.2 = z then q.1 else 0).sum

/-- Negated logarithmic weights. -/
def i4P2NegWeights (u : List (ℤ × α)) : List (ℤ × α) := u.map fun q => (-q.1, q.2)

variable {K : α → ℝ → ℝ} {z : α} {g : α → ℝ → ℝ}

omit [DecidableEq α] in
theorem i4_p2_monomial_ne (h : I4P2Alphabet K z g) {v : ℝ} (hv : v ≠ 0) (u : List (ℤ × α))
    {t : ℝ} (ht : t ∈ Ioo 0 1) : i4P2Monomial g v u t ≠ 0 := by
  refine mul_ne_zero hv ?_
  induction u with
  | nil => exact one_ne_zero
  | cons q u ih => exact mul_ne_zero (zpow_ne_zero _ (h.letter_ne q.2 t ht)) ih

omit [DecidableEq α] in
theorem i4_p2_monomial_hasDerivAt (h : I4P2Alphabet K z g) (v : ℝ) (u : List (ℤ × α))
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (i4P2Monomial g v u)
      (i4P2Monomial g v u t * (u.map fun q => (q.1 : ℝ) * K q.2 t).sum) t := by
  have H : HasDerivAt (fun t => (u.map fun q => g q.2 t ^ q.1).prod)
      ((u.map fun q => g q.2 t ^ q.1).prod * (u.map fun q => (q.1 : ℝ) * K q.2 t).sum) t := by
    induction u with
    | nil => simpa using hasDerivAt_const t (1 : ℝ)
    | cons q u ih =>
      have hg := h.letter_ne q.2 t ht
      have hd := (hasDerivAt_zpow q.1 (g q.2 t) (Or.inl hg)).comp t (h.letter_deriv q.2 t ht)
      refine (hd.mul ih).congr_deriv ?_
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Function.comp_apply]
      rw [zpow_sub_one₀ hg]
      field_simp
  exact (H.const_mul v).congr_deriv (by rw [i4P2Monomial, mul_assoc])

/-- Local factorization of a monomial at the start of the interval. -/
theorem i4_p2_monomial_local (h : I4P2Alphabet K z g) (v : ℝ) (u : List (ℤ × α)) :
    ∃ U : ℝ → ℝ, U 0 = v ∧ DifferentiableAt ℝ U 0 ∧
      ∀ t : ℝ, 0 < t → i4P2Monomial g v u t = t ^ i4P2BaseOrder z u * U t := by
  induction u with
  | nil =>
    exact ⟨fun _ => v, rfl, differentiableAt_const v, fun t _ => by
      simp [i4P2Monomial, i4P2BaseOrder]⟩
  | cons q u ih =>
    obtain ⟨U, h0, hd, he⟩ := ih
    have hs (t : ℝ) : i4P2Monomial g v (q :: u) t = g q.2 t ^ q.1 * i4P2Monomial g v u t := by
      simp only [i4P2Monomial, List.map_cons, List.prod_cons]
      ring
    by_cases hq : q.2 = z
    · refine ⟨U, h0, hd, fun t ht => ?_⟩
      have hb : i4P2BaseOrder z (q :: u) = q.1 + i4P2BaseOrder z u := by
        simp [i4P2BaseOrder, hq]
      rw [hs, he t ht, hq, h.letter_base, hb, zpow_add₀ ht.ne', mul_assoc]
    · refine ⟨fun t => g q.2 t ^ q.1 * U t, ?_, ?_, fun t ht => ?_⟩
      · simp only [h.letter_zero _ hq, one_zpow, one_mul, h0]
      · refine DifferentiableAt.mul ?_ hd
        exact (differentiableAt_zpow.mpr (Or.inl (by rw [h.letter_zero _ hq]; norm_num))).comp 0
          (h.letter_diff q.2)
      · have hb : i4P2BaseOrder z (q :: u) = i4P2BaseOrder z u := by
          simp [i4P2BaseOrder, hq]
        rw [hs, he t ht, hb]
        ring

/-- The combination obtained by prefixing weighted letters. -/
noncomputable def i4P2Prefix (u : List (ℤ × α)) (S : I4ReciprocalSum α) : I4ReciprocalSum α :=
  u.flatMap fun q => S.map fun r => ((q.1 : ℝ) * r.1, q.2 :: r.2)

theorem i4_p2_word_value_append (S T : I4ReciprocalSum α) (t : ℝ) :
    i4P2WordValue K z (S ++ T) t = i4P2WordValue K z S t + i4P2WordValue K z T t := by
  simp only [i4P2WordValue, List.map_append, List.sum_append]

theorem i4_p2_word_value_const (c t : ℝ) : i4P2WordValue K z [(c, [])] t = c := by
  simp [i4P2WordValue, i4OuterWord]

private theorem i4_p2_letter_prefix_deriv (h : I4P2Alphabet K z g) (n : ℤ) (a : α)
    (S : I4ReciprocalSum α) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (i4P2WordValue K z (S.map fun r => ((n : ℝ) * r.1, a :: r.2)))
      ((n : ℝ) * K a t * i4P2WordValue K z S t) t := by
  induction S with
  | nil =>
    change HasDerivAt (fun _ => 0) ((n : ℝ) * K a t * 0) t
    rw [mul_zero]
    exact hasDerivAt_const t 0
  | cons r S ih =>
    have H := ((i4_hasDerivAt_outer_word_cons h.base h.cont h.bound a r.2 ht).const_mul
      ((n : ℝ) * r.1)).add ih
    refine H.congr_deriv ?_
    simp only [i4P2WordValue, List.map_cons, List.sum_cons]
    ring

theorem i4_p2_prefix_hasDerivAt (h : I4P2Alphabet K z g) (u : List (ℤ × α))
    (S : I4ReciprocalSum α) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (i4P2WordValue K z (i4P2Prefix u S))
      ((u.map fun q => (q.1 : ℝ) * K q.2 t).sum * i4P2WordValue K z S t) t := by
  induction u with
  | nil =>
    change HasDerivAt (fun _ => 0) (0 * i4P2WordValue K z S t) t
    rw [zero_mul]
    exact hasDerivAt_const t 0
  | cons q u ih =>
    have H := (i4_p2_letter_prefix_deriv h q.1 q.2 S ht).add ih
    refine (H.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [List.map_cons, List.sum_cons]
      ring
    · exact i4_p2_word_value_append _ _ s

private theorem i4_p2_word_expansion_nonempty (h : I4P2Alphabet K z g) (S : I4ReciprocalSum α)
    (hS : ∀ q ∈ S, q.2 ≠ []) :
    ∃ P : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (i4P2WordValue K z S) P ∧
      P.coeff 0 = 0 := by
  induction S with
  | nil =>
    exact ⟨C 0, i4_outer_log_expansion_const (𝓝[>] 0) 0, coeff_C_zero⟩
  | cons q S ih =>
    obtain ⟨P, hP, hP0⟩ := ih fun r hr => hS r (List.mem_cons_of_mem _ hr)
    have hq : q.2.length ≠ 0 := fun e => hS q List.mem_cons_self (List.length_eq_zero_iff.mp e)
    refine ⟨_, i4_outer_log_expansion_congr (i4_outer_log_expansion_add
      (i4_outer_log_expansion_mul_const
        (i4_outer_word_expansion_zero h.base h.cont h.bound q.2) q.1) hP)
      (Eventually.of_forall fun _ => rfl), ?_⟩
    rw [coeff_add, hP0, add_zero, mul_coeff_zero]
    split <;> simp [mul_coeff_zero, coeff_X_pow, Ne.symm hq]

theorem i4_p2_word_expansion (h : I4P2Alphabet K z g) (S : I4ReciprocalSum α) :
    ∃ P : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (i4P2WordValue K z S) P := by
  induction S with
  | nil => exact ⟨C 0, i4_outer_log_expansion_const (𝓝[>] 0) 0⟩
  | cons q S ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨_, i4_outer_log_expansion_congr (i4_outer_log_expansion_add
      (i4_outer_log_expansion_mul_const
        (i4_outer_word_expansion_zero h.base h.cont h.bound q.2) q.1) hP)
      (Eventually.of_forall fun _ => rfl)⟩

theorem i4_p2_word_initial_expansion (h : I4P2Alphabet K z g) (c : ℝ) (u : List (ℤ × α))
    (S : I4ReciprocalSum α) :
    ∃ P : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0)
      (i4P2WordValue K z ((c, []) :: i4P2Prefix u S)) P ∧ P.coeff 0 = c := by
  obtain ⟨P, hP, hP0⟩ := i4_p2_word_expansion_nonempty h (i4P2Prefix u S) (by
    intro q hq
    obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hq
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
    exact List.cons_ne_nil _ _)
  refine ⟨C c + P, i4_outer_log_expansion_congr
    (i4_outer_log_expansion_add (i4_outer_log_expansion_const _ c) hP) ?_, ?_⟩
  · refine Eventually.of_forall fun t => ?_
    change _ = i4P2WordValue K z ([(c, [])] ++ i4P2Prefix u S) t
    rw [i4_p2_word_value_append, i4_p2_word_value_const]
  · rw [coeff_add, coeff_C_zero, hP0, add_zero]

/-- A function with the logarithmic derivative of a monomial, times a word value, is a word
value once its finite part at zero is known. -/
theorem i4_p2_eq_word_value (h : I4P2Alphabet K z g) {f : ℝ → ℝ} {c : ℝ} (u : List (ℤ × α))
    (S : I4ReciprocalSum α)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f
      ((u.map fun q => (q.1 : ℝ) * K q.2 t).sum * i4P2WordValue K z S t) t)
    (hf0 : ∃ P : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) f P ∧ P.coeff 0 = c)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    f t = i4P2WordValue K z ((c, []) :: i4P2Prefix u S) t := by
  obtain ⟨P, hP, hP0⟩ := hf0
  obtain ⟨Q, hQ, hQ0⟩ := i4_p2_word_initial_expansion h c u S
  refine i4_outer_eq_of_deriv_of_constant_coeff hf (fun s hs => ?_) hP hQ (hP0.trans hQ0.symm) ht
  have H := (hasDerivAt_const s c).add (i4_p2_prefix_hasDerivAt h u S hs)
  refine (H.congr_deriv (zero_add _)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  change i4P2WordValue K z ([(c, [])] ++ i4P2Prefix u S) r = _
  rw [i4_p2_word_value_append, i4_p2_word_value_const]
  rfl

omit [DecidableEq α] in
theorem i4_p2_neg_weights_sum (u : List (ℤ × α)) (t : ℝ) :
    ((i4P2NegWeights u).map fun q => (q.1 : ℝ) * K q.2 t).sum =
      -(u.map fun q => (q.1 : ℝ) * K q.2 t).sum := by
  induction u with
  | nil => simp [i4P2NegWeights]
  | cons q u ih =>
    simp only [i4P2NegWeights, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

section Polylog

variable (h : I4P2Alphabet K z g) {v : ℝ} (hv : v ≠ 0) (u : List (ℤ × α))

include h hv

theorem i4_p2_log_monomial {t : ℝ} (ht : t ∈ Ioo 0 1) :
    log (i4P2Monomial g v u t) =
      i4P2WordValue K z ((log v, []) :: i4P2Prefix u [(1, [])]) t := by
  obtain ⟨U, h0, hd, he⟩ := i4_p2_monomial_local h v u
  refine i4_p2_eq_word_value h (f := fun s => log (i4P2Monomial g v u s)) u _
    (fun s hs => ?_) ?_ ht
  · have hn := i4_p2_monomial_ne h hv u hs
    refine ((i4_p2_monomial_hasDerivAt h v u hs).log hn).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hn, i4_p2_word_value_const, mul_one]
  · refine ⟨_, i4_outer_log_expansion_congr
      (i4_p2_log_unit_expansion (n := i4P2BaseOrder z u) (h0 ▸ hv) hd) ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [he s hs]
    · simp [h0, mul_coeff_zero]

theorem i4_p2_dilog_monomial (S : I4ReciprocalSum α)
    (h1 : ∀ s ∈ Ioo (0 : ℝ) 1, i4P2Monomial g v u s ≠ 1)
    (hS : ∀ s ∈ Ioo (0 : ℝ) 1, log (1 - i4P2Monomial g v u s) = i4P2WordValue K z S s)
    (hS0 : ∃ P : Polynomial ℝ, I4OuterLogExpansion (𝓝[>] 0) (i4P2WordValue K z S) P)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    i4RealDilog (i4P2Monomial g v u t) = i4P2WordValue K z
      ((i4P2DilogFinite (i4P2BaseOrder z u) v, []) :: i4P2Prefix (i4P2NegWeights u) S) t := by
  obtain ⟨U, h0, hd, he⟩ := i4_p2_monomial_local h v u
  refine i4_p2_eq_word_value h (f := fun s => i4RealDilog (i4P2Monomial g v u s)) _ _
    (fun s hs => ?_) ?_ ht
  · have hn := i4_p2_monomial_ne h hv u hs
    refine ((i4_hasDerivAt_real_dilog (h1 s hs) hn).comp s
      (i4_p2_monomial_hasDerivAt h v u hs)).congr_deriv ?_
    rw [i4_p2_neg_weights_sum, ← hS s hs]
    field_simp
  · obtain ⟨P, hP⟩ := hS0
    have hL : I4OuterLogExpansion (𝓝[>] 0)
        (fun s => log (1 - s ^ i4P2BaseOrder z u * U s)) P := by
      refine i4_outer_log_expansion_congr hP ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [← hS s hs, he s hs.1]
    obtain ⟨Q, hQ, hQ0⟩ := i4_p2_dilog_unit_expansion (h0 ▸ hv) hd hL
    refine ⟨Q, i4_outer_log_expansion_congr hQ ?_, by rw [hQ0, h0]⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he s hs]

omit [DecidableEq α] hv in
private theorem i4_p2_monomial_side (h1 : ∀ s ∈ Ioo (0 : ℝ) 1, i4P2Monomial g v u s ≠ 1) :
    (∀ s ∈ Ioo (0 : ℝ) 1, i4P2Monomial g v u s < 1) ∨
      ∀ s ∈ Ioo (0 : ℝ) 1, 1 < i4P2Monomial g v u s := by
  have hc : ContinuousOn (i4P2Monomial g v u) (Ioo 0 1) := fun s hs =>
    (i4_p2_monomial_hasDerivAt h v u hs).continuousAt.continuousWithinAt
  by_contra! H
  obtain ⟨⟨a, ha, ha1⟩, b, hb, hb1⟩ := H
  obtain ⟨c, hc, hc1⟩ := isPreconnected_Ioo.intermediate_value hb ha hc ⟨hb1, ha1⟩
  exact h1 c hc hc1

theorem i4_p2_trilog_monomial (S : I4ReciprocalSum α)
    (h1 : ∀ s ∈ Ioo (0 : ℝ) 1, i4P2Monomial g v u s ≠ 1)
    (hS : ∀ s ∈ Ioo (0 : ℝ) 1, i4RealDilog (i4P2Monomial g v u s) = i4P2WordValue K z S s)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    i4RealTrilog (i4P2Monomial g v u t) = i4P2WordValue K z
      ((i4P2TrilogFinite (i4P2BaseOrder z u) v, []) :: i4P2Prefix u S) t := by
  obtain ⟨U, h0, hd, he⟩ := i4_p2_monomial_local h v u
  refine i4_p2_eq_word_value h (f := fun s => i4RealTrilog (i4P2Monomial g v u s)) _ _
    (fun s hs => ?_) ?_ ht
  · have hn := i4_p2_monomial_ne h hv u hs
    refine ((i4_hasDerivAt_real_trilog (h1 s hs) hn).comp s
      (i4_p2_monomial_hasDerivAt h v u hs)).congr_deriv ?_
    rw [← hS s hs]
    field_simp
  · have hside : (∀ᶠ s in 𝓝[>] (0 : ℝ), s ^ i4P2BaseOrder z u * U s < 1) ∨
        ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 < s ^ i4P2BaseOrder z u * U s := by
      refine (i4_p2_monomial_side h u h1).imp (fun H => ?_) fun H => ?_ <;>
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs <;>
        rw [← he s hs.1] <;> exact H s hs
    obtain ⟨Q, hQ, hQ0⟩ := i4_p2_trilog_unit_expansion (h0 ▸ hv) hd hside
    refine ⟨Q, i4_outer_log_expansion_congr hQ ?_, by rw [hQ0, h0]⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he s hs]

omit hv in
/-- Leading units of a monomial of order zero and of its complement. -/
theorem i4_p2_monomial_complement {v' : ℝ} (hv' : v' ≠ 0) (u' : List (ℤ × α))
    (hc : ∀ s ∈ Ioo (0 : ℝ) 1, 1 - i4P2Monomial g v u s = i4P2Monomial g v' u' s)
    (hn : i4P2BaseOrder z u = 0) :
    if i4P2BaseOrder z u' = 0 then 1 - v = v' else v = 1 := by
  obtain ⟨U, h0, hd, he⟩ := i4_p2_monomial_local h v u
  obtain ⟨V, k0, kd, ke⟩ := i4_p2_monomial_local h v' u'
  have hU : Tendsto (fun s => 1 - U s) (𝓝[>] 0) (𝓝 (1 - v)) := by
    rw [← h0]
    exact (hd.continuousAt.const_sub 1).mono_left nhdsWithin_le_nhds
  have hV : Tendsto V (𝓝[>] 0) (𝓝 v') := by
    rw [← k0]
    exact kd.continuousAt.mono_left nhdsWithin_le_nhds
  have hE : (fun s => 1 - U s) =ᶠ[𝓝[>] 0] fun s => s ^ i4P2BaseOrder z u' * V s := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have H := hc s hs
    rw [he s hs.1, hn, zpow_zero, one_mul, ke s hs.1] at H
    exact H
  have hp {m : ℤ} (hm : 0 < m) : Tendsto (fun s : ℝ => s ^ m) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuousAt_zpow₀ (0 : ℝ) m (Or.inr hm.le)).tendsto).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_zpow _ hm.ne'] at this
  split
  · next hm =>
    refine tendsto_nhds_unique hU (hV.congr' (hE.mono fun s hs => ?_))
    simp only [hs, hm, zpow_zero, one_mul]
  · next hm =>
    rcases lt_or_gt_of_ne hm with hm | hm
    · exfalso
      apply hv'
      have H := (hp (neg_pos.mpr hm)).mul hU
      rw [zero_mul] at H
      refine tendsto_nhds_unique (hV.congr' ?_) H
      filter_upwards [hE, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
      rw [hs, ← mul_assoc, ← zpow_add₀ hs0.ne', neg_add_cancel, zpow_zero, one_mul]
    · have H := (hp hm).mul hV
      rw [zero_mul] at H
      linarith [tendsto_nhds_unique (hU.congr' hE) H]

end Polylog

end QED.ThreeLoopE

end
