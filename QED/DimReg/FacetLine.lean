/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetConv
import QED.DimReg.LPCont

/-!
# Continuation of Lee–Pomeransky integrals by the facet relations

For a word `L` in the rows, `FacetFamily.cont L` applies the facet relation once for each letter
and ends with integrals at raised arguments. It is a function of the point `(ν, d)`; it equals
the integral where that converges and no slack is `0, -1, -2, …` (`cont_eq`).

The word that repeats the list of rows `K` times gives the continuation along lines. The main
results have the form of the facts used of `QED.DimReg.LineCont.LineFamily`:
* `FacetFamily.meromorphicOn_Jline`, `FacetFamily.eventually_Jline_eq`;
* `FacetFamily.continuousAt_Jline_pos`: continuity at `λ = 0` for positive labels, `d ∉ ℚ`;
* `FacetFamily.exists_lpLine_pos_of_eventually_converges`: along any direction for which the
  integral converges for large `re λ`, the endpoint value at a positive label is the same.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory QED.DimReg QED.DimReg.Sector
open QED.DimReg.TwoLoopSESector (atRe eventually_re_gt halfPlane zero_mem_halfPlane Irr
  exists_open_of_atRe eventuallyEq_nhdsNE_of_atRe)

namespace QED.DimReg.LineCont.FacetFamily

open LineFamily (natZ natShift_lineNu lineD_add_two)

variable {N : ℕ} (F : FacetFamily N)

/-! ### The continuation along a word of rows -/

/-- The integral, continued by one facet relation for each letter of the word. -/
noncomputable def cont : List (List ℤ) → (Fin N → ℂ) → ℂ → ℂ
  | [], ν, d => lpIntegral F.g ν d
  | u :: L, ν, d => d / 2 / slack u ν d * F.shiftSum u (cont L) ν d

/-- No slack is `0` or a negative integer. -/
def NonRes (ν : Fin N → ℂ) (d : ℂ) : Prop := ∀ u ∈ F.U, ∀ k : ℕ, slack u ν d ≠ -k

variable {F}

theorem NonRes.shift {ν : Fin N → ℂ} {d : ℂ} (h : F.NonRes ν d) {t : List ℕ × ℕ} (ht : t ∈ F.G) :
    F.NonRes (natShift ν (expFn N t.1)) (d + 2) := fun u hu k hk => by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (F.valid u hu t ht)
  refine h u hu (k + m) ?_
  rw [slack_shift, hm] at hk
  push_cast at hk ⊢
  linear_combination hk

variable (F)

theorem nonRes_of_re_pos {ν : Fin N → ℂ} {d : ℂ} (h : ∀ u ∈ F.U, 0 < (slack u ν d).re) :
    F.NonRes ν d := fun u hu k hk => by
  have := h u hu
  rw [hk, neg_re, natCast_re] at this
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Positive integer labels and irrational dimensions are not resonant. -/
theorem nonRes_of_pos {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d) :
    F.NonRes (fun i => (n i : ℂ)) d := fun u hu k hk => by
  simp only [slack] at hk
  by_cases h0 : u.getD N 0 = 0
  · obtain ⟨hnn, i, hi⟩ := F.zero_row u hu h0
    have h1 : u.getD i 0 * n i ≤ ∑ j : Fin N, u.getD j 0 * n j :=
      Finset.single_le_sum (f := fun j : Fin N => u.getD j 0 * n j)
        (fun j _ => mul_nonneg (hnn j) (by linarith [hn j])) (Finset.mem_univ i)
    rw [h0, Int.cast_zero, zero_mul, add_zero] at hk
    have h2 : ∑ j : Fin N, u.getD j 0 * n j = -(k : ℤ) := by exact_mod_cast hk
    nlinarith [hn i, Int.natCast_nonneg k]
  · refine hd (-2 * (k + ∑ j : Fin N, u.getD j 0 * n j) / u.getD N 0) ?_
    have hc : (u.getD N 0 : ℂ) ≠ 0 := by exact_mod_cast h0
    push_cast
    rw [eq_div_iff hc]
    linear_combination 2 * hk

/-- **The word continuation equals the integral** where it converges off the resonances. -/
theorem cont_eq {L : List (List ℤ)} (hL : ∀ u ∈ L, u ∈ F.U) {ν : Fin N → ℂ} {d : ℂ}
    (h0 : LPConvergent F.g ν d) (hn : F.NonRes ν d) : F.cont L ν d = lpIntegral F.g ν d := by
  induction L generalizing ν d with
  | nil => rfl
  | cons u L ih =>
    have hs : slack u ν d ≠ 0 := by simpa using hn u (hL u List.mem_cons_self) 0
    have he : F.shiftSum u (F.cont L) ν d = F.shiftSum u (lpIntegral F.g) ν d :=
      congrArg List.sum (List.map_congr_left fun t ht => by
        rw [ih (fun v hv => hL v (List.mem_cons_of_mem u hv)) (F.convergent_shift h0 ht)
          (hn.shift ht)])
    rw [cont, he, div_mul_eq_mul_div, ← F.facet_relation u ν d h0, mul_div_cancel_left₀ _ hs]

/-- **The word continuation along a line** is meromorphic at a point where each slack has real
part greater than minus the number of its letters; off the resonances it is analytic. -/
theorem meromorphicAt_cont {L : List (List ℤ)} (hL : ∀ u ∈ L, u ∈ F.U) (v : Fin N → ℕ) (k : ℕ)
    (n : Fin N → ℤ) (d : ℂ) {l₀ : ℂ}
    (h : ∀ u ∈ F.U, 0 < (slack u (lineNu v n l₀) (lineD k d l₀)).re + L.count u) :
    MeromorphicAt (fun l => F.cont L (lineNu v n l) (lineD k d l)) l₀ ∧
      (F.NonRes (lineNu v n l₀) (lineD k d l₀) →
        AnalyticAt ℂ (fun l => F.cont L (lineNu v n l) (lineD k d l)) l₀) := by
  induction L generalizing n d with
  | nil =>
    have := F.analyticAt_lpIntegral_line v k n d (l₀ := l₀) (by simpa using h)
    exact ⟨this.meromorphicAt, fun _ => this⟩
  | cons u L ih =>
    have hterm : ∀ t ∈ F.G, rowNat N u t.1 ≠ 0 → _ := fun t ht h0 =>
      ih (fun v hv => hL v (List.mem_cons_of_mem u hv)) (n + natZ (expFn N t.1)) (d + 2)
        fun u' hu' => by
          rw [← natShift_lineNu, ← lineD_add_two, slack_shift, add_re, intCast_re]
          have h1 := h u' hu'
          have h2 := F.valid u' hu' t ht
          rw [List.count_cons] at h1
          push_cast at h1
          split_ifs at h1 with he
          · obtain rfl : u = u' := by simpa using he
            have h3 : (1 : ℝ) ≤ rowNat N u t.1 := by
              exact_mod_cast (show 1 ≤ rowNat N u t.1 by omega)
            linarith
          · have h3 : (0 : ℝ) ≤ rowNat N u' t.1 := by exact_mod_cast h2
            linarith
    have hd : AnalyticAt ℂ (fun l => lineD k d l / 2) l₀ := by unfold lineD; fun_prop
    have hs : AnalyticAt ℂ (fun l => slack u (lineNu v n l) (lineD k d l)) l₀ := by
      simp only [slack_line]; fun_prop
    simp only [cont, shiftSum, natShift_lineNu, lineD_add_two]
    constructor
    · refine (hd.meromorphicAt.div hs.meromorphicAt).mul
        (LPSectorData.meromorphicAt_list_sum _ fun t ht => ?_)
      by_cases h0 : rowNat N u t.1 = 0
      · simp only [h0, zero_mul, Int.cast_zero]; exact MeromorphicAt.const _ _
      · exact (MeromorphicAt.const _ _).mul (hterm t ht h0).1
    · intro hn
      have hs0 : slack u (lineNu v n l₀) (lineD k d l₀) ≠ 0 := by
        simpa using hn u (hL u List.mem_cons_self) 0
      refine (hd.div hs hs0).mul (LPSectorData.analyticAt_list_sum _ fun t ht => ?_)
      by_cases h0 : rowNat N u t.1 = 0
      · simp only [h0, zero_mul, Int.cast_zero]; exact analyticAt_const
      · refine analyticAt_const.mul ((hterm t ht h0).2 ?_)
        rw [← natShift_lineNu, ← lineD_add_two]
        exact hn.shift ht

/-! ### The word for a half-plane -/

/-- The list of rows, repeated `K` times. -/
def word (K : ℕ) : List (List ℤ) := (List.replicate K F.U).flatten

theorem mem_of_mem_word {K : ℕ} {u : List ℤ} (h : u ∈ F.word K) : u ∈ F.U := by
  obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 h
  rwa [(List.mem_replicate.1 hl).2] at hu

theorem le_count_word (K : ℕ) {u : List ℤ} (hu : u ∈ F.U) : K ≤ (F.word K).count u := by
  rw [word, List.count_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  exact Nat.le_mul_of_pos_right _ (List.count_pos_iff.2 hu)

/-- A number of repetitions that suffices on the half-plane `re λ > -1`. -/
noncomputable def lineK (v : Fin N → ℕ) (k : ℕ) (n : Fin N → ℤ) (d : ℂ) : ℕ :=
  (F.U.map fun u => ⌈|(slack u (fun i => (n i : ℂ)) d).re| + |(rowSlope u v k : ℝ)| + 1⌉₊).sum

theorem le_lineK (v : Fin N → ℕ) (k : ℕ) (n : Fin N → ℤ) (d : ℂ) {u : List ℤ} (hu : u ∈ F.U) :
    |(slack u (fun i => (n i : ℂ)) d).re| + |(rowSlope u v k : ℝ)| + 1 ≤ F.lineK v k n d :=
  (Nat.le_ceil _).trans (Nat.cast_le.2 (List.le_sum_of_mem (List.mem_map_of_mem hu)))

variable {F} {v : Fin N → ℕ} {k : ℕ} {n : Fin N → ℤ} {d : ℂ} {K : ℕ}

theorem re_slack_line (u : List ℤ) (l : ℂ) : (slack u (lineNu v n l) (lineD k d l)).re =
    (slack u (fun i => (n i : ℂ)) d).re + rowSlope u v k * l.re := by
  simp [slack_line]

theorem slack_add_count_pos (hv : ∀ u ∈ F.U, 0 ≤ rowSlope u v k) (hK : F.lineK v k n d ≤ K)
    {l : ℂ} (hl : l ∈ halfPlane) {u : List ℤ} (hu : u ∈ F.U) :
    0 < (slack u (lineNu v n l) (lineD k d l)).re + (F.word K).count u := by
  have h1 := F.le_lineK v k n d hu
  have h2 : (F.lineK v k n d : ℝ) ≤ (F.word K).count u := by
    exact_mod_cast hK.trans (F.le_count_word K hu)
  have h3 : (0 : ℝ) ≤ rowSlope u v k := by exact_mod_cast hv u hu
  have h4 : -1 < l.re := hl
  rw [abs_of_nonneg h3] at h1
  rw [re_slack_line]
  nlinarith [neg_abs_le (slack u (fun i => (n i : ℂ)) d).re]

theorem meromorphicOn_word (hv : ∀ u ∈ F.U, 0 ≤ rowSlope u v k) (hK : F.lineK v k n d ≤ K) :
    MeromorphicOn (fun l => F.cont (F.word K) (lineNu v n l) (lineD k d l)) halfPlane :=
  fun _ hl => (F.meromorphicAt_cont (fun _ => F.mem_of_mem_word) v k n d
    fun _ hu => slack_add_count_pos hv hK hl hu).1

theorem lineNu_at_zero (v : Fin N → ℕ) (n : Fin N → ℤ) :
    lineNu v n 0 = fun i => (n i : ℂ) := by funext i; simp [lineNu]

theorem lineD_at_zero (k : ℕ) (d : ℂ) : lineD k d 0 = d := by simp [lineD]

theorem continuousAt_word (hv : ∀ u ∈ F.U, 0 ≤ rowSlope u v k) (hK : F.lineK v k n d ≤ K)
    (hn : ∀ i, 1 ≤ n i) (hd : Irr d) :
    ContinuousAt (fun l => F.cont (F.word K) (lineNu v n l) (lineD k d l)) 0 :=
  ((F.meromorphicAt_cont (fun _ => F.mem_of_mem_word) v k n d
    fun _ hu => slack_add_count_pos hv hK zero_mem_halfPlane hu).2 (by
      rw [lineNu_at_zero, lineD_at_zero]; exact F.nonRes_of_pos hn hd)).continuousAt

theorem eventually_slack_pos {u : List ℤ} (hu : 1 ≤ rowSlope u v k) :
    ∀ᶠ l in atRe, 0 < (slack u (lineNu v n l) (lineD k d l)).re := by
  filter_upwards [eventually_re_gt |(slack u (fun i => (n i : ℂ)) d).re|] with l hl
  have h1 : (1 : ℝ) ≤ rowSlope u v k := by exact_mod_cast hu
  rw [re_slack_line]
  nlinarith [neg_abs_le (slack u (fun i => (n i : ℂ)) d).re,
    abs_nonneg (slack u (fun i => (n i : ℂ)) d).re]

/-! ### The continuation along the certified direction -/

variable (F)

theorem one_le_rowSlope {u : List ℤ} (hu : u ∈ F.U) : 1 ≤ rowSlope u F.w F.h := F.slope u hu

theorem rowSlope_nonneg {u : List ℤ} (hu : u ∈ F.U) : 0 ≤ rowSlope u F.w F.h :=
  zero_le_one.trans (F.slope u hu)

/-- **The continued Lee–Pomeransky integral along the line** `λ ↦ (n + λw, d₀ + 2hλ)`. -/
noncomputable def Jline (n : Fin N → ℤ) (d₀ : ℂ) : ℂ → ℂ := fun l =>
  F.cont (F.word (F.lineK F.w F.h n d₀)) (lineNu F.w n l) (lineD F.h d₀ l)

theorem meromorphicOn_Jline (n : Fin N → ℤ) (d₀ : ℂ) : MeromorphicOn (F.Jline n d₀) halfPlane :=
  meromorphicOn_word (fun _ => F.rowSlope_nonneg) le_rfl

theorem eventually_word_eq (n : Fin N → ℤ) (d₀ : ℂ) (K : ℕ) :
    ∀ᶠ l in atRe, LPConvergent F.g (lineNu F.w n l) (lineD F.h d₀ l) ∧
      lpIntegral F.g (lineNu F.w n l) (lineD F.h d₀ l) =
        F.cont (F.word K) (lineNu F.w n l) (lineD F.h d₀ l) := by
  have h : ∀ᶠ l in atRe, ∀ u ∈ F.U, 0 < (slack u (lineNu F.w n l) (lineD F.h d₀ l)).re :=
    (eventually_all_finite F.U.finite_toSet).2 fun u hu =>
      eventually_slack_pos (F.one_le_rowSlope hu)
  filter_upwards [h] with l hl
  have hc := F.lpConvergent_of_slack hl
  exact ⟨hc, (F.cont_eq (fun _ => F.mem_of_mem_word) hc (F.nonRes_of_re_pos hl)).symm⟩

/-- **For `re λ` large the integral converges and equals the continuation.** -/
theorem eventually_Jline_eq (n : Fin N → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, LPConvergent F.g (lineNu F.w n l) (lineD F.h d₀ l) ∧
      lpIntegral F.g (lineNu F.w n l) (lineD F.h d₀ l) = F.Jline n d₀ l :=
  F.eventually_word_eq n d₀ _

theorem continuousAt_Jline_pos {m : Fin N → ℤ} (hm : ∀ j, 1 ≤ m j) {d₀ : ℂ} (hd : Irr d₀) :
    ContinuousAt (F.Jline m d₀) 0 :=
  continuousAt_word (fun _ => F.rowSlope_nonneg) le_rfl hm hd

/-- At a positive label the endpoint value does not depend on the number of repetitions. -/
theorem Jline_pos_eq_cont {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d) {K : ℕ}
    (hK : F.lineK F.w F.h n d ≤ K) :
    F.Jline n d 0 = F.cont (F.word K) (fun i => (n i : ℂ)) d := by
  have hs := fun u => F.rowSlope_nonneg (u := u)
  have h := tendsto_nhds_unique (((F.continuousAt_Jline_pos hn hd).tendsto.mono_left
    nhdsWithin_le_nhds).congr' (eventuallyEq_nhdsNE_of_atRe (F.meromorphicOn_Jline n d)
      (meromorphicOn_word hs hK) (((F.eventually_Jline_eq n d).and
        (F.eventually_word_eq n d K)).mono fun l h => h.1.2.symm.trans h.2.2)
      zero_mem_halfPlane))
    ((continuousAt_word hs hK hn hd).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [lineNu_at_zero, lineD_at_zero] using h

/-! ### Other directions -/

/-- At real arguments the integral is a nonnegative real number, positive if it converges. -/
theorem lpIntegral_ofReal (ν : Fin N → ℝ) (d : ℝ) : ∃ m : ℝ, 0 ≤ m ∧
    lpIntegral F.g (fun i => (ν i : ℂ)) d = m ∧
      (LPConvergent F.g (fun i => (ν i : ℂ)) d → 0 < m) := by
  have he : ∀ x ∈ posOrthant N, lpIntegrand F.g (fun i => (ν i : ℂ)) d x =
      ((‖lpIntegrand F.g (fun i => (ν i : ℂ)) d x‖ : ℝ) : ℂ) := fun x hx => by
    have hg := F.g_pos hx
    rw [norm_lpIntegrand _ _ _ hx hg, lpIntegrand]
    push_cast
    rw [ofReal_cpow hg.le]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by
        rw [ofReal_cpow (mem_posOrthant.1 hx i).le]; simp
    · simp
  refine ⟨∫ x in posOrthant N, ‖lpIntegrand F.g (fun i => (ν i : ℂ)) d x‖,
    integral_nonneg fun _ => norm_nonneg _, ?_, fun hc => ?_⟩
  · rw [lpIntegral, setIntegral_congr_fun (measurableSet_posOrthant N) he]
    exact integral_ofReal
  · rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
      hc.norm]
    have hsub : posOrthant N ⊆ (Function.support fun x =>
        ‖lpIntegrand F.g (fun i => (ν i : ℂ)) d x‖) ∩ posOrthant N := fun x hx => by
      refine ⟨?_, hx⟩
      have hx' := mem_posOrthant.1 hx
      rw [Function.mem_support, norm_lpIntegrand _ _ _ hx (F.g_pos hx)]
      exact (mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx' i) _)
        (Real.rpow_pos_of_pos (F.g_pos hx) _)).ne'
    refine lt_of_lt_of_le (IsOpen.measure_pos volume ?_ ⟨fun _ => 1, ?_⟩) (measure_mono hsub)
    · exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi
    · exact mem_posOrthant.2 fun _ => one_pos

/-- **Signs of the slacks where the integral converges**, for every valid row. -/
theorem slack_sign_of_convergent {u : List ℤ} (hu : ∀ t ∈ F.G, 0 ≤ rowNat N u t.1)
    {ν : Fin N → ℂ} {d : ℂ} (h0 : LPConvergent F.g ν d) :
    (0 < d.re → 0 ≤ (slack u ν d).re) ∧ (d.re ≤ 0 → (slack u ν d).re ≤ 0) := by
  rw [lpConvergent_iff_lpConvergent_re F.measurable_g fun x hx => F.g_pos hx] at h0
  have hrel := F.facet_relation u _ _ h0
  obtain ⟨m, -, hm, hpos⟩ := F.lpIntegral_ofReal (fun i => (ν i).re) d.re
  have hm0 := hpos h0
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ F.shiftSum u (lpIntegral F.g)
      (fun i => ((ν i).re : ℂ)) d.re = s := by
    unfold shiftSum
    generalize F.G = P at hu
    induction P with
    | nil => exact ⟨0, le_rfl, by simp⟩
    | cons t P ih =>
      obtain ⟨s, hs0, hs⟩ := ih fun t ht => hu t (List.mem_cons_of_mem _ ht)
      obtain ⟨m, hm0, hm, -⟩ := F.lpIntegral_ofReal
        (fun i => (ν i).re + expFn N t.1 i) (d.re + 2)
      refine ⟨(rowNat N u t.1 * t.2 : ℤ) * m + s, add_nonneg (mul_nonneg ?_ hm0) hs0, ?_⟩
      · exact_mod_cast mul_nonneg (hu t List.mem_cons_self) (Int.natCast_nonneg t.2)
      · rw [List.map_cons, List.sum_cons, hs]
        push_cast at hm ⊢
        rw [← hm]
        rfl
  have hsl : slack u (fun i => ((ν i).re : ℂ)) d.re = ((slack u ν d).re : ℂ) := by
    rw [re_slack]; simp only [slack]; push_cast; ring
  rw [hm, hs, hsl] at hrel
  have hrel' : (slack u ν d).re * m = d.re / 2 * s := by exact_mod_cast hrel
  constructor <;> intro hd
  · exact nonneg_of_mul_nonneg_left (hrel' ▸ mul_nonneg (by linarith) hs0) hm0
  · by_contra hc
    have := mul_pos (not_le.1 hc) hm0
    nlinarith

/-- A direction for which the integral converges for large `re λ` has nonnegative slopes. -/
theorem rowSlope_nonneg_of_converges {w : Fin N → ℕ} {h : ℕ} {n : Fin N → ℤ}
    (hn : ∀ i, 1 ≤ n i) {d : ℂ}
    (hc : ∀ᶠ l in atRe, LPConvergent F.g (lineNu w n l) (lineD h d l)) {u : List ℤ}
    (hu : u ∈ F.U) : 0 ≤ rowSlope u w h := by
  by_contra hneg
  have hneg' : (rowSlope u w h : ℝ) ≤ -1 := by exact_mod_cast (show rowSlope u w h ≤ -1 by omega)
  obtain ⟨V, -, ⟨l, hl⟩, -, hV⟩ := exists_open_of_atRe (hc.and (eventually_re_gt
    (|(slack u (fun i => (n i : ℂ)) d).re| + |d.re|)))
  obtain ⟨hcl, hre⟩ := hV l hl
  have h1 := abs_nonneg (slack u (fun i => (n i : ℂ)) d).re
  have h2 := abs_nonneg d.re
  have hD : (lineD h d l).re = d.re + 2 * h * l.re := by simp [lineD]
  rcases lt_or_ge 0 (lineD h d l).re with hd | hd
  · have h3 := (F.slack_sign_of_convergent (F.valid u hu) hcl).1 hd
    rw [re_slack_line] at h3
    nlinarith [le_abs_self (slack u (fun i => (n i : ℂ)) d).re]
  · have hh : h = 0 := by
      by_contra hh
      have : (1 : ℝ) ≤ h := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hh
      nlinarith [neg_abs_le d.re]
    rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨i⟩⟩
    · exact hneg (by simp [rowSlope, hh])
    · let e : List ℤ := (unitExp i).map Nat.cast
      have he : ∀ j : ℕ, e[j]?.getD 0 = if j = i then 1 else 0 := fun j => by
        have := congrArg (Nat.cast (R := ℤ)) (ZPoly.getD_unitExp i j)
        rw [List.getD_eq_getElem?_getD] at this
        simp only [e, List.getElem?_map]
        cases h : (unitExp (i : ℕ))[j]? <;> simpa [h] using this
      have hNi : N ≠ i := i.isLt.ne'
      have h3 := (F.slack_sign_of_convergent (u := e) (fun t _ => by
        simp [rowNat, he, hNi, Fin.val_inj]) hcl).2 hd
      have h4 : slack e (lineNu w n l) (lineD h d l) = n i + w i * l := by
        simp [slack, he, hNi, Fin.val_inj, lineNu]
      rw [h4] at h3
      have h5 : (1 : ℝ) ≤ n i := by exact_mod_cast hn i
      simp only [add_re, mul_re, intCast_re, natCast_re, natCast_im, zero_mul, sub_zero] at h3
      nlinarith [Nat.cast_nonneg (α := ℝ) (w i)]

/-- **Other directions.** At a positive label, along any line on which the integral converges for
large `re λ`, there is a continuation with the same endpoint value as the certified line. -/
theorem exists_lpLine_pos_of_eventually_converges (w : Fin N → ℕ) (h : ℕ) (n : Fin N → ℤ)
    (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d)
    (hc : ∀ᶠ l in atRe, LPConvergent F.g (lineNu w n l) (lineD h d l)) :
    ∃ J : ℂ → ℂ, MeromorphicOn J halfPlane ∧ ContinuousAt J 0 ∧ J 0 = F.Jline n d 0 ∧
      ∀ᶠ l in atRe, J l = lpIntegral F.g (lineNu w n l) (lineD h d l) := by
  have hs := fun u => F.rowSlope_nonneg_of_converges hn hc (u := u)
  have hK := le_max_left (F.lineK w h n d) (F.lineK F.w F.h n d)
  refine ⟨_, meromorphicOn_word hs hK, continuousAt_word hs hK hn hd, ?_, ?_⟩
  · simp only [lineNu_at_zero, lineD_at_zero]
    exact (F.Jline_pos_eq_cont hn hd (le_max_right _ _)).symm
  · have hr : ∀ᶠ l in atRe, ∀ u ∈ F.U, ∀ j : ℕ, slack u (lineNu w n l) (lineD h d l) ≠ -j :=
      (eventually_all_finite F.U.finite_toSet).2 fun u hu => by
        rcases (hs u hu).eq_or_lt with h0 | h0
        · refine Eventually.of_forall fun l j => ?_
          rw [slack_line, ← h0, Int.cast_zero, zero_mul, add_zero]
          exact F.nonRes_of_pos hn hd u hu j
        · filter_upwards [eventually_slack_pos (u := u) (n := n) (d := d) h0] with l hl j hj
          rw [hj, neg_re, natCast_re] at hl
          linarith [Nat.cast_nonneg (α := ℝ) j]
    filter_upwards [hc, hr] with l hcl hl
    exact F.cont_eq (fun _ => F.mem_of_mem_word) hcl hl

end QED.DimReg.LineCont.FacetFamily
