/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordCross
public import QED.Polylog.PVWordRule

/-!
# Matching of principal values where the pole goes through infinity
-/

@[expose] public section

open Set Filter Polynomial Real QED.ThreeLoopE
open scoped Topology

namespace QED.Polylog

/-- **Words with letters of two sizes**: the letters `s i` with `b i`, and `y * s i` else. -/
theorem mwordInf_reg_two {ι : Type*} [DecidableEq ι] {o : ι} {s : ι → ℝ → ℝ} {l : ι → ℝ}
    {b : ι → Bool} {w : List ι} (hb : b o = false) (h0 : ∀ y, s o y = 0) (hl0 : l o = 0)
    (hl : ∀ i ∈ w, i ≠ o → 0 < l i)
    (h : ∀ i ∈ w, i ≠ o → ∃ C, ∀ᶠ y in 𝓝[>] 0, |s i y - l i| ≤ C * y) :
    MwordReg (𝓝[>] 0) (fun y => mwordInf (w.map fun i => if b i then s i y else y * s i y))
      (mwordConv (fun u => mwordInf (u.map fun i => if b i then l i else 0))
        (fun v => if ∀ i ∈ v, b i = false then mwordInf (v.map l) else 0) w) := by
  let r : ι → ℝ → ℝ := fun i y => if b i then s i y else y * s i y
  have hs : ∃ m M N, MwordSplit r (fun i => if b i then l i else 0) b m M N w := by
    refine MwordSplit.of_forall fun i hi => ?_
    by_cases hi0 : i = o
    · subst hi0
      refine ⟨1, 1, 1, by norm_num, le_rfl, le_rfl, le_rfl, by simp [hb], by simp [hb],
        by simp [hb], ?_⟩
      filter_upwards [mword_eventually_unit] with y hy
      simp [r, h0, hb, hy.1.le]
    · obtain ⟨C, hC⟩ := h i hi hi0
      cases hbi : b i with
      | true =>
        exact MwordSplit.of_lead (n := 0) (C := C) (hl i hi hi0) (by simpa [r, hbi] using hC)
          (by simp [hbi]) (by simp [hbi])
      | false =>
        refine MwordSplit.of_lead (n := 1) (C := C) (hl i hi hi0) ?_ (by simp [hbi])
          (by simp [hbi])
        filter_upwards [hC, self_mem_nhdsWithin] with y h1 (hy : 0 < y)
        simp only [r, hbi, Bool.false_eq_true, ite_false, pow_one, ← mul_sub, abs_mul,
          abs_of_pos hy]
        exact (mul_le_mul_of_nonneg_left h1 hy.le).trans_eq (by ring)
  obtain ⟨m, M, N, hs⟩ := hs
  have hV (v : List ι) (hv : ∀ i ∈ v, i ∈ w) (hbv : ∀ i ∈ v, b i = false) :
      MwordReg (𝓝[>] 0) (fun y => mwordInf (v.map (r · y))) (mwordInf (v.map l)) := by
    have hp : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ i ∈ v, i ≠ o → 0 < s i y := by
      refine (eventually_all_finite v.finite_toSet).2 fun i hi => ?_
      by_cases hi0 : i = o
      · simp [hi0]
      obtain ⟨C, hC⟩ := h i (hv i hi) hi0
      have ht : Tendsto (fun y : ℝ => C * y) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      filter_upwards [hC, ht.eventually_lt_const (hl i (hv i hi) hi0)] with y h1 h2 _
      linarith [(abs_le.1 h1).1]
    refine (mwordReg_scale (A := fun u => mwordInf (u.map l)) h0 hp (fun u hu => ?_) 1).congr
      (Eventually.of_forall fun y => ?_)
    · exact mwordInf_reg h0 hl0 (fun i hi => hl i (hv i (hu.subset hi)))
        fun i hi => h i (hv i (hu.subset hi))
    · exact congrArg mwordInf (List.map_congr_left fun i hi => by simp [r, hbv i hi])
  have h1 := hs.inf_small (w := w) (fun v hv hbv => (hV v hv hbv).slow) fun i hi => hi
  refine MwordReg.of_small (mwordConv_reg (F := fun _ u => mwordInf (u.map _))
    (G := MwordSplit.tail r b) fun u v huv => (mwordReg_const _ _).mul ?_) h1
  by_cases hbv : ∀ i ∈ v, b i = false
  · simpa only [MwordSplit.tail, ite_eq_left hbv] using
      hV v (fun i hi => huv ▸ List.mem_append_right _ hi) hbv
  · simpa only [MwordSplit.tail, ite_eq_right hbv] using mwordReg_const _ 0

section Value

variable {r : ℕ → ℝ} {C : ℝ} {i j : ℕ}

theorem mwordInf_div_one (h0 : r 0 = 0) (hC : 0 < C) (hi : i ≠ 0 → 0 < r i) :
    mwordInf [r i / C] = mwordInf [r i] + (1 - if i = 0 then 1 else 0) * log C := by
  by_cases hi0 : i = 0
  · simp [hi0, h0, mwordInf_c0]
  · have h1 := hi hi0
    rw [mwordInf_singleton (div_pos h1 hC), mwordInf_singleton h1, log_div h1.ne' hC.ne',
      ite_eq_right hi0]
    ring

theorem mwordInf_div_two (h0 : r 0 = 0) (hC : 0 < C) (hi : i ≠ 0 → 0 < r i)
    (hj : j ≠ 0 → 0 < r j) : mwordInf [r i / C, r j / C] = mwordInf [r i, r j] +
      log C * mwordInf [r j] - (if j = 0 then 1 else 0) * log C * mwordInf [r i] +
      (1 - 2 * (if j = 0 then 1 else 0) + (if i = 0 then 1 else 0) * if j = 0 then 1 else 0) *
        (log C ^ 2 / 2) := by
  have h1 := mwordInf_exp (o := 0) (r := r) h0 3 [i, j] (by simp)
    (by simpa using ⟨hi, hj⟩) (-log C)
  have e (x : ℝ) : exp (-log C) * x = x / C := by rw [exp_neg, exp_log hC]; ring
  simp only [List.map_cons, List.map_nil, e] at h1
  rw [h1]
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
    simp [Finset.sum_range_succ, mwordScaleVar, mwordVar, mwordGapSum, hi0, hj0, h0,
      mwordInf_c0, Nat.factorial] <;> first | ring1 | exact Or.inl (by norm_num)

/-- The words of the pole letter. -/
theorem mwordInf_pole (hC : 0 < C) : mwordInf [C] = -log C ∧
    mwordInf [C, 0] = -(π ^ 2 / 6) - log C ^ 2 / 2 ∧
    mwordInf [0, C] = π ^ 2 / 6 + log C ^ 2 / 2 ∧
    mwordInf [0, C, C] = zeta3 - log C ^ 3 / 6 ∧
    mwordInf [C, 0, 0] = -log C * (π ^ 2 / 6) - log C ^ 3 / 6 ∧
    mwordInf [1, 0, 0] = 0 ∧ mwordInf [1, 0, 1] = -2 * zeta3 ∧ mwordInf [1, 1, 0] = zeta3 := by
  have b1 := mwordInf_mul [1] [0, 0] (by simp) (by simp)
  have b2 := mwordInf_mul [1] [0, 1] (by simp) (by simp)
  have b3 := mwordInf_mul [1] [1, 0] (by simp) (by simp)
  simp [HPL.shuffle, HPL.shuffleAux, mwordInf_c1, mwordInf_c001, mwordInf_c010,
    mwordInf_c011] at b1 b2 b3
  have h00 : mwordInf [0, 0] = 0 := mwordInf_zeros (by simp [MwordZeros]) (by simp)
  have h1 (w : List ℕ) (hw : w.length < 4) := mwordInf_exp (o := 0)
    (r := fun i => if i = 0 then 0 else 1) (by simp) 4 w hw (fun i _ hi => by simp [hi]) (log C)
  have a1 := h1 [1] (by simp)
  have a2 := h1 [1, 0] (by simp)
  have a3 := h1 [0, 1] (by simp)
  have a4 := h1 [0, 1, 1] (by simp)
  have a5 := h1 [1, 0, 0] (by simp)
  simp [Finset.sum_range_succ, mwordScaleVar, mwordVar, mwordGapSum, exp_log hC, mwordInf_c0,
    mwordInf_c1, mwordInf_c10, mwordInf_c01, mwordInf_c11, mwordInf_c011, Nat.factorial,
    h00] at a1 a2 a3 a4 a5
  refine ⟨a1, by linarith, a3, by linarith, ?_, ?_, ?_, ?_⟩ <;> linarith

end Value

section Pole

variable {c : ℕ → ℝ → ℝ} {q : ℝ → ℝ} {b : ℝ} {i j d : ℕ}

theorem mword_rate {f F : ℝ → ℝ} {l : ℝ} (hF : DifferentiableAt ℝ F 0) (h0 : F 0 = l)
    (he : ∀ ε > 0, f ε = F ε) : ∃ C, ∀ᶠ ε in 𝓝[>] 0, |f ε - l| ≤ C * ε := by
  obtain ⟨C, hC⟩ := hF.hasDerivAt.isBigO_sub.bound
  refine ⟨C, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with ε h1 (h2 : 0 < ε)
  simpa [he ε h2, h0, abs_of_pos h2] using h1

theorem MwordReg.cast {l : Filter ℝ} {f : ℝ → ℝ} {A B : ℝ} (h : MwordReg l f A) (e : A = B) :
    MwordReg l f B := e ▸ h

/-- Letters at a point `b`, where the letter `d` has a pole. -/
structure PvPole (c : ℕ → ℝ → ℝ) (q : ℝ → ℝ) (b : ℝ) (d : ℕ) (S : List ℕ) : Prop where
  zero : ∀ y, c 0 y = 0
  pole : ∀ y, c d y = q y / (b - y)
  diff : DifferentiableAt ℝ q b
  pos : 0 < q b
  letter : ∀ i ∈ S, i ≠ 0 → 0 < c i b
  letterD : ∀ i ∈ S, DifferentiableAt ℝ (c i) b
  ne : d ∉ S

namespace PvPole

variable {S : List ℕ} (h : PvPole c q b d S)

include h

theorem line (σ : ℝ) (hi : i ∈ S) : DifferentiableAt ℝ (fun ε => c i (b + σ * ε)) 0 :=
  DifferentiableAt.comp (0 : ℝ) (by simpa using h.letterD i hi) (by fun_prop)

theorem lineq (σ : ℝ) : DifferentiableAt ℝ (fun ε => q (b + σ * ε)) 0 :=
  DifferentiableAt.comp (0 : ℝ) (by simpa using h.diff) (by fun_prop)

theorem right_pole {ε : ℝ} : -c d (b + ε) = q (b + ε) / ε := by
  rw [h.pole, sub_add_cancel_left, div_neg, neg_neg]

/-- The left side. -/
theorem left_reg {w : List ℕ} (hw : ∀ i ∈ w, i = d ∨ i ∈ S) (hd : d ≠ 0) :
    MwordReg (𝓝[>] 0) (fun ε => mwordInf (w.map (c · (b - ε))))
      (mwordConv (fun u => mwordInf (u.map fun i => if i = d then q b else 0))
        (fun v => if ∀ i ∈ v, i ≠ d then mwordInf (v.map (c · b)) else 0) w) := by
  let s : ℕ → ℝ → ℝ := fun i ε => if i = d then q (b + -1 * ε) else c i (b + -1 * ε)
  let l : ℕ → ℝ := fun i => if i = d then q b else c i b
  let r : ℕ → ℝ → ℝ := fun i ε => if decide (i = d) then s i ε else ε * s i ε
  have hs0 (y : ℝ) : s 0 y = 0 := by simp [s, hd.symm, h.zero]
  have hrate (i : ℕ) (hi : i = d ∨ i ∈ S) : DifferentiableAt ℝ (s i) 0 := by
    by_cases e : i = d
    · simpa only [s, e, ite_true] using h.lineq (-1)
    · simpa only [s, e, ite_false] using h.line (-1) (hi.resolve_left e)
  have hl (i : ℕ) (hi : i = d ∨ i ∈ S) (h0 : i ≠ 0) : 0 < l i := by
    by_cases e : i = d
    · simpa only [l, e, ite_true] using h.pos
    · simpa only [l, e, ite_false] using h.letter i (hi.resolve_left e) h0
  have hsl (i : ℕ) : s i 0 = l i := by simp [s, l]
  have h1 (u : List ℕ) (hu : u.Sublist w) := mwordInf_reg_two (o := 0) (s := s) (l := l)
    (b := fun i => decide (i = d)) (w := u) (by simp [hd.symm]) hs0 (by simp [l, hd.symm, h.zero])
    (fun i hi => hl i (hw i (hu.subset hi)))
    fun i hi _ => mword_rate (hrate i (hw i (hu.subset hi))) (hsl i) fun _ _ => rfl
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ w, i ≠ 0 → 0 < r i ε := by
    refine (eventually_all_finite w.finite_toSet).2 fun i hi => ?_
    by_cases h0 : i = 0
    · simp [h0]
    filter_upwards [nhdsWithin_le_nhds ((hrate i (hw i hi)).continuousAt.eventually_const_lt
      ((hl i (hw i hi) h0).trans_eq (hsl i).symm)), self_mem_nhdsWithin] with ε h3 (h4 : 0 < ε) _
    simp only [r]
    split_ifs
    exacts [h3, mul_pos h4 h3]
  refine ((mwordReg_scale (o := 0) (r := r) (by simp [r, hs0]) h2 h1 (-1)).congr ?_).cast ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine congrArg mwordInf (List.map_congr_left fun i _ => ?_)
    by_cases e : i = d
    · simp [r, s, e, h.pole, ← sub_eq_add_neg, div_eq_inv_mul]
    · simp [r, s, e, ← sub_eq_add_neg, hε.ne']
  · refine mwordConv_congr fun u v _ => ?_
    congr 1
    · exact congrArg mwordInf (List.map_congr_left fun i _ => by by_cases e : i = d <;> simp [l, e])
    · simp only [decide_eq_false_iff_not]
      split_ifs with hv
      · exact congrArg mwordInf (List.map_congr_left fun i hi => by simp [l, hv i hi])
      · rfl

theorem shift_reg {w : List (Option ℕ)} (hw : ∀ i, some i ∈ w → i ∈ S) :
    MwordReg (𝓝[>] 0) (fun ε => mwordInf (w.map (pvShift c (fun y => -c d y) · (b + ε))))
      (mwordInf (w.map fun i => if i = none then 0 else q b)) := by
  let r : Option ℕ → ℝ → ℝ := fun i ε => i.elim 0 fun i => ε * c i (b + 1 * ε) + q (b + 1 * ε)
  have hr (i : ℕ) (hi : some i ∈ w) : DifferentiableAt ℝ (r (some i)) 0 :=
    (differentiableAt_id.mul (h.line 1 (hw i hi))).add (h.lineq 1)
  have hr0 (i : ℕ) : r (some i) 0 = q b := by simp [r]
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ w, i ≠ none → 0 < r i ε := by
    refine (eventually_all_finite w.finite_toSet).2 fun i hi => ?_
    rcases i with _ | i
    · simp
    · exact nhdsWithin_le_nhds (((hr i hi).continuousAt.eventually_const_lt
        (h.pos.trans_eq (hr0 i).symm)).mono fun _ h _ => h)
  refine (mwordReg_scale (o := none) (r := r) (fun _ => rfl) h2 (fun u hu => mwordInf_reg
    (o := none) (fun _ => rfl) rfl ?_ ?_) (-1)).congr ?_
  · rintro (_ | i) _ h0
    exacts [absurd rfl h0, by simpa using h.pos]
  · rintro (_ | i) hi h0
    exacts [absurd rfl h0, mword_rate (hr i (hu.subset hi)) (by simp [hr0]) fun _ _ => rfl]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine congrArg mwordInf (List.map_congr_left fun i _ => ?_)
    rcases i with _ | i
    · simp [r, pvShift]
    · simp only [r, pvShift, h.right_pole, Option.elim, one_mul, zpow_neg_one]
      field_simp

theorem below_reg {w : List (Option ℕ)} (hw : ∀ i, some i ∈ w → i ∈ S) :
    MwordReg (𝓝[>] 0) (fun ε => mwordInf (w.map (pvBelow c (fun y => -c d y) · (b + ε))))
      (mwordConv (fun u => mwordInf (u.map fun i => if i = none then 1 else 0))
        (fun v => if none ∉ v then mwordInf (v.map fun i => i.elim 1 (c · b / q b)) else 0) w) := by
  let s : Option ℕ → ℝ → ℝ := fun i ε =>
    i.elim 1 fun i => c i (b + 1 * ε) / (q (b + 1 * ε) + ε * c i (b + 1 * ε))
  refine ((mwordInf_reg_two (o := some 0) (s := s) (l := fun i => i.elim 1 (c · b / q b))
    (b := Option.isNone) (w := w) rfl (fun y => by simp [s, h.zero]) (by simp [h.zero]) ?_ ?_).congr
      ?_).cast ?_
  · rintro (_ | i) hi h0
    exacts [one_pos, div_pos (h.letter i (hw i hi) fun e => h0 (by rw [e])) h.pos]
  · rintro (_ | i) hi h0
    · exact ⟨0, by simp [s]⟩
    · refine mword_rate (F := s (some i)) ?_ (by simp [s]) fun _ _ => rfl
      exact (h.line 1 (hw i hi)).div ((h.lineq 1).add (differentiableAt_id.mul
        (h.line 1 (hw i hi)))) (by simpa using h.pos.ne')
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine congrArg mwordInf (List.map_congr_left fun i _ => ?_)
    rcases i with _ | i
    · simp [s, pvBelow]
    · simp only [s, pvBelow, h.right_pole, Option.elim, one_mul, Option.isNone_some,
        Bool.false_eq_true, ite_false]
      rw [div_add' _ _ _ hε.ne', div_div_eq_mul_div]
      ring
  · refine mwordConv_congr fun u v _ => ?_
    congr 1
    · exact congrArg mwordInf (List.map_congr_left fun i _ => by cases i <;> simp)
    · refine ite_congr (propext ⟨fun h1 h2 => by simpa using h1 _ h2, fun h1 i hi => ?_⟩)
        (fun _ => rfl) fun _ => rfl
      rcases i with _ | i
      exacts [absurd hi h1, rfl]

theorem log_reg (hi : i ∈ S) :
    MwordReg (𝓝[>] 0) (fun ε => log (-c d (b + ε) + c i (b + ε))) (log (q b)) := by
  have h1 : DifferentiableAt ℝ (fun ε => q (b + 1 * ε) + ε * c i (b + 1 * ε)) 0 :=
    (h.lineq 1).add (differentiableAt_id.mul (h.line 1 hi))
  have h2 := (mwordReg_of_hasDerivAt (h1.hasDerivAt.log (by simpa using h.pos.ne'))).sub
    (mwordReg_log _)
  refine (h2.congr ?_).cast (by simp)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.continuousAt.eventually_ne
    (by simpa using h.pos.ne'))] with ε (hε : 0 < ε) h3
  rw [← log_div h3 hε.ne', h.right_pole, one_mul]
  congr 1
  field_simp

theorem one_reg (hi : i ∈ S) :
    MwordReg (𝓝[>] 0) (fun ε => mwordInf [c i (b + ε)]) (mwordInf [c i b]) := by
  refine mwordInf_reg (o := 0) (e := fun i ε => c i (b + ε)) (k := (c · b)) (w := [i])
    (fun _ => h.zero _) (h.zero b) (by simpa using h.letter i hi) ?_
  simpa using fun _ => mword_rate (h.line 1 hi) (by simp) fun ε _ => by rw [one_mul]

theorem tau_reg (hi : i ∈ S) (hS : 0 ∈ S) :
    MwordReg (𝓝[>] 0) (fun ε => pvTau (-c d (b + ε)) (c i (b + ε)))
      ((if i = 0 then 1 else 0) * log (q b)) := by
  by_cases h0 : i = 0
  · simpa [h0, h.zero, pvTau] using h.log_reg hS
  · refine ((mwordReg_const _ 0).congr ?_).cast (by simp [h0])
    filter_upwards [nhdsWithin_le_nhds ((h.line 1 hi).continuousAt.eventually_const_lt
      ((h.letter i hi h0).trans_eq (by simp)))] with ε h1
    rw [one_mul] at h1
    simp [pvTau, h1.ne']

/-- The right side: `a = -c d` is positive and the letters are nonnegative. -/
theorem right_ev (hi : i ∈ S) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -c d (b + ε) ∧ 0 ≤ c i (b + ε) := by
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ c i (b + 1 * ε) := by
    by_cases h0 : i = 0
    · simp [h0, h.zero]
    · exact nhdsWithin_le_nhds (((h.line 1 hi).continuousAt.eventually_const_lt
        ((h.letter i hi h0).trans_eq (by simp))).mono fun _ h => h.le)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((h.lineq
    1).continuousAt.eventually_const_lt (h.pos.trans_eq (by simp))), h2] with ε (hε : 0 < ε) h1 h2
  rw [one_mul] at h1 h2
  exact ⟨h.right_pole ▸ div_pos h1 hε, h2⟩

theorem right_nil (hS : 0 ∈ S) : MwordReg (𝓝[>] 0) (fun ε => mwordInfPV (c d (b + ε)) [])
    (mwordInf [q b]) := by
  refine (((h.log_reg hS).const_mul (-1)).congr ?_).cast (by simp [(mwordInf_pole h.pos).1])
  filter_upwards [h.right_ev hS] with ε hε
  simpa [h.zero] using (mwordInfPV_neg_nil hε.1).symm

theorem right_one (hi : i ∈ S) (hS : 0 ∈ S) : MwordReg (𝓝[>] 0) (fun ε =>
    mwordInfPV (c d (b + ε)) [c i (b + ε)] - π ^ 2 / 2)
      (mwordInf [q b, 0] + mwordInf [q b] * mwordInf [c i b]) := by
  have hl := h.log_reg hS
  simp only [h.zero, add_zero] at hl
  have h1 := (((h.shift_reg (w := [none, some i]) (by simpa using hi)).sub (h.below_reg
    (w := [none, some i]) (by simpa using hi))).sub (hl.mul ((h.below_reg (w := [some i])
      (by simpa using hi)).add (h.tau_reg hi hS)))).sub (mwordReg_const _ (π ^ 2 / 2))
  refine (h1.congr ?_).cast ?_
  · filter_upwards [h.right_ev hi] with ε hε
    simpa [pvShift, pvBelow] using (mwordInfPV_neg_one hε.1 hε.2).symm
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := mwordInf_pole h.pos
    simp [mwordConv, p1, p2, p3, mwordInf_c10, mwordInf_c1, mwordInf_c0,
      mwordInf_div_one (r := (c · b)) (h.zero b) h.pos (h.letter i hi)]
    split_ifs <;> ring

theorem right_two (hi : i ∈ S) (hj : j ∈ S) (hS : 0 ∈ S) : MwordReg (𝓝[>] 0) (fun ε =>
    mwordInfPV (c d (b + ε)) [c i (b + ε), c j (b + ε)] - π ^ 2 / 2 *
      (log (-c d (b + ε) + c i (b + ε)) + mwordInf [c j (b + ε)]))
      (mwordInf [q b, 0, 0] + mwordInf [q b, 0] * mwordInf [c j b] +
        mwordInf [q b] * mwordInf [c i b, c j b]) := by
  have hl := h.log_reg hS
  simp only [h.zero, add_zero] at hl
  have hw (w : List (Option ℕ)) (hw : ∀ k, some k ∈ w → k = i ∨ k = j) :=
    h.below_reg (w := w) fun k hk => (hw k hk).elim (· ▸ hi) (· ▸ hj)
  have hs (w : List (Option ℕ)) (hw : ∀ k, some k ∈ w → k = i ∨ k = j) :=
    h.shift_reg (w := w) fun k hk => (hw k hk).elim (· ▸ hi) (· ▸ hj)
  have ti := h.tau_reg hi hS
  have tj := h.tau_reg hj hS
  have h1 := ((((hs [none, some i, some j] (by simp)).add ((hs [none, some i] (by simp)).mul
    ((hw [some j] (by simp)).add tj))).add (((hw [none, none, some j] (by simp)).add
      (hw [none, some i, none] (by simp))).sub (hw [none, some i, some j] (by simp)))).sub
        ((hw [none, some i] (by simp)).mul tj)).sub (hl.mul
          (((((hw [some i, some j] (by simp)).sub (hw [none, some j] (by simp))).sub
            (hw [some i, none] (by simp))).add ((hw [some i] (by simp)).mul tj)).add
              ((ti.mul tj).const_mul (1 / 2))))
  have h2 := h1.sub (((h.log_reg hi).add (h.one_reg hj)).const_mul (π ^ 2 / 2))
  refine (h2.congr ?_).cast ?_
  · filter_upwards [h.right_ev hi, h.right_ev hj] with ε hε hε'
    have := mwordInfPV_neg_two hε.1 hε.2 hε'.2
    rw [neg_neg] at this
    rw [this]
    simp only [pvShift, pvBelow, List.map_cons, List.map_nil]
    ring
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := mwordInf_pole h.pos
    have h00 : mwordInf [0, 0] = 0 := mwordInf_zeros (by simp [MwordZeros]) (by simp)
    simp [mwordConv, p1, p2, p3, p4, p5, p6, p7, p8, mwordInf_c10, mwordInf_c1, mwordInf_c0,
      mwordInf_c11, mwordInf_c01, h00,
      mwordInf_div_one (r := (c · b)) (h.zero b) h.pos (h.letter i hi),
      mwordInf_div_one (r := (c · b)) (h.zero b) h.pos (h.letter j hj),
      mwordInf_div_two (r := (c · b)) (h.zero b) h.pos (h.letter i hi) (h.letter j hj)]
    split_ifs <;> ring


end PvPole

end Pole

end QED.Polylog
