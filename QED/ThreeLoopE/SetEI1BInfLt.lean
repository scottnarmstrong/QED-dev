/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEI1BRhoLt
public import QED.Polylog.MovingWordInf

/-!
# Side B, chart `lt`: the limits of the tables at `s = ∞`

`i1BLtInf T g` is the regularized value of the table `T` at `s = ∞`, a sum of products of words at
infinity in the moving letters and words in `g`. `I1BLtInfZero T` says that it is zero for all
`g > 0`; this is the form that a check by derivatives in `g` gives. It is not proved in this file
for any table.

* `I1BLtVanish.of_inf`: if the tables without the outermost letter tend to `0` and the regularized
  value is zero, then the table tends to `0`.
* `i1BLtA_mem_of_inf`: the row pair is in the class, **under the four hypotheses** `I1BLtInfZero`.
-/

@[expose] public section

open Real Set QED.Polylog Filter Topology Polynomial

namespace QED.ThreeLoopE

/-- The regularized value of a table at `s = ∞`. -/
noncomputable def i1BLtInf (T : List I1TabTerm) (g : ℝ) : ℝ :=
  (T.map fun c => (c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
    mwordInf (c.2.2.2.1.map (i1WB2SLt g)) * mword (c.2.2.2.2.map i1WB2GLt) g).sum

/-- The regularized value at `s = ∞` is zero for every `g > 0`. -/
def I1BLtInfZero (T : List I1TabTerm) : Prop := ∀ g, 0 < g → i1BLtInf T g = 0

/-- The polynomial in `log s` of a table at `s = ∞`. -/
noncomputable def i1BLtAsym (T : List I1TabTerm) (g : ℝ) : ℝ[X] :=
  (T.map fun c => C ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
    mword (c.2.2.2.2.map i1WB2GLt) g) * mwordAsym (c.2.2.2.1.map (i1WB2SLt g))).sum

variable {T U : List I1TabTerm} {g : ℝ}

theorem i1BLtAsym_append : i1BLtAsym (T ++ U) g = i1BLtAsym T g + i1BLtAsym U g := by
  simp [i1BLtAsym]

theorem i1BLtAsym_coeff_zero : (i1BLtAsym T g).coeff 0 = i1BLtInf T g := by
  induction T with
  | nil => simp [i1BLtAsym, i1BLtInf]
  | cons c T ih =>
    simp only [i1BLtAsym, i1BLtInf, List.map_cons, List.sum_cons, coeff_add] at ih ⊢
    rw [ih, coeff_C_mul, mwordInf]
    ring

theorem i1BLtAsym_tendsto (hg : 0 < g) (T : List I1TabTerm) :
    Tendsto (fun s => i1TabSum (i1WB2SLt g) i1WB2GLt T s g - (i1BLtAsym T g).eval (log s))
      atTop (𝓝 0) := by
  induction T with
  | nil => simp [i1TabSum, i1BLtAsym]
  | cons c T ih =>
    have h := mword_expansion_atTop (w := c.2.2.2.1.map (i1WB2SLt g)) fun r hr => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hr
      exact i1WB2SLt_nonneg hg a
    have h2 := (((h 0).const_mul ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 *
      mword (c.2.2.2.2.map i1WB2GLt) g)).add ih)
    rw [mul_zero, add_zero] at h2
    refine h2.congr fun s => ?_
    simp only [i1TabSum_cons, i1BLtAsym, List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C,
      pow_zero, mul_one]
    ring

/-- A table that tends to `0` has the polynomial `0`. -/
theorem i1BLtAsym_eq_zero (hg : 0 < g)
    (h : Tendsto (fun s => i1TabSum (i1WB2SLt g) i1WB2GLt T s g) atTop (𝓝 0)) :
    i1BLtAsym T g = 0 := by
  have h1 := (h.sub (i1BLtAsym_tendsto hg T)).comp tendsto_exp_atTop
  simp only [sub_self, Function.comp_def, sub_sub_cancel, log_exp] at h1
  by_contra h0
  rcases Nat.eq_zero_or_pos (i1BLtAsym T g).natDegree with hd | hd
  · rw [eq_C_of_natDegree_eq_zero hd] at h1 h0
    simp only [eval_C] at h1
    exact h0 (by rw [tendsto_nhds_unique tendsto_const_nhds h1, C_0])
  · have h2 := (i1BLtAsym T g).abs_tendsto_atTop (natDegree_pos_iff_degree_pos.1 hd)
    exact not_tendsto_nhds_of_tendsto_atTop h2 0 (by simpa using h1.abs)

/-- The higher coefficients come from the tables without the outermost letter. -/
theorem i1BLtAsym_coeff_succ {N : ℕ} (hT : i1BLetters N T) (n : ℕ) :
    (i1BLtAsym T g).coeff (n + 1) =
      (∑ l ∈ Finset.range N, (i1BLtAsym (i1BStrip l T) g).coeff n) / (n + 1) := by
  induction T with
  | nil => simp [i1BLtAsym, i1BStrip]
  | cons c T ih =>
    obtain ⟨m, d, k, v, w⟩ := c
    have h1 := ih fun c hc => hT c (List.mem_cons_of_mem _ hc)
    have hv : ∀ a ∈ v, a < N := hT _ List.mem_cons_self
    have e (c : I1TabTerm) (T : List I1TabTerm) : i1BLtAsym (c :: T) g =
        C ((c.1 : ℝ) / c.2.1 * i1WB2Const c.2.2.1 * mword (c.2.2.2.2.map i1WB2GLt) g) *
          mwordAsym (c.2.2.2.1.map (i1WB2SLt g)) + i1BLtAsym T g := by simp [i1BLtAsym]
    rw [e, coeff_add, h1, coeff_C_mul]
    cases v with
    | nil => simp [i1BStrip, mwordAsym, coeff_one]
    | cons a v =>
      have h3 (l : ℕ) : (i1BLtAsym (i1BStrip l ((m, d, k, a :: v, w) :: T)) g).coeff n =
          (if l = a then (m : ℝ) / d * i1WB2Const k * mword (w.map i1WB2GLt) g *
            (mwordAsym (v.map (i1WB2SLt g))).coeff n else 0) +
            (i1BLtAsym (i1BStrip l T) g).coeff n := by
        by_cases h : l = a
        · subst h
          simp only [i1BStrip, List.filterMap_cons, ↓reduceIte, e, coeff_add, coeff_C_mul]
        · simp [i1BStrip, h, Ne.symm h]
      simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
        hv a List.mem_cons_self, ↓reduceIte, List.map_cons, mwordAsym_coeff_succ]
      ring

/-- **From the regularized value to the limit.** -/
theorem I1BLtVanish.of_inf (hT : i1BLetters 9 T)
    (h3 : ∀ l ∈ Finset.Ico 3 9, ∀ S G s g, i1TabSum S G (i1BStrip l T) s g = 0)
    (h0 : I1BLtVanish (i1BLtE T)) (h1 : I1BLtVanish (i1BStrip 2 T)) (hv : I1BLtInfZero T) :
    I1BLtVanish T := by
  intro g hg
  have e3 (l : ℕ) (hl : l ∈ Finset.Ico 3 9) : i1BLtAsym (i1BStrip l T) g = 0 :=
    i1BLtAsym_eq_zero hg (by simp [h3 l hl])
  have e0 := i1BLtAsym_eq_zero hg (h0 g hg)
  rw [i1BLtE, i1BLtAsym_append] at e0
  have e1 := i1BLtAsym_eq_zero hg (h1 g hg)
  have hp : i1BLtAsym T g = 0 := by
    ext n
    rw [coeff_zero]
    cases n with
    | zero => rw [i1BLtAsym_coeff_zero, hv g hg]
    | succ n =>
      have e0 := congrArg (coeff · n) e0
      simp only [coeff_add, coeff_zero] at e0
      rw [i1BLtAsym_coeff_succ hT, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _
        (show 0 ≤ 3 by norm_num) (show 3 ≤ 9 by norm_num),
        Finset.sum_eq_zero (s := Finset.Ico 3 9) fun l hl => by rw [e3 l hl, coeff_zero]]
      simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.sub_zero, zero_add, add_zero, e1, coeff_zero]
      rw [e0, zero_div]
  simpa [hp] using i1BLtAsym_tendsto hg T

theorem i1BLtVanish_of_zero (h : ∀ S G s g, i1TabSum S G T s g = 0) : I1BLtVanish T := fun g _ => by
  simp [h]

/-- **The row pair is in the class**, if the regularized values at `s = ∞` of four tables are
zero. -/
theorem i1BLtA_mem_of_inf (hA : I1BLtInfZero i1BLtA) (h0 : I1BLtInfZero i1BLtE0)
    (h1 : I1BLtInfZero i1BLtE1) (h00 : I1BLtInfZero i1BLtE00) :
    WexpMem {0, 1} (i1BLtRho i1BLtA) := by
  have lE {T : List I1TabTerm} (h : i1BLetters 9 T) : i1BLetters 9 (i1BLtE T) :=
    h.strip.append h.strip
  have mem {l : ℕ} (hl : l ∈ Finset.Ico 3 9) : l ∈ Finset.Ico 2 9 := by
    simp only [Finset.mem_Ico] at hl ⊢; omega
  have m2 : 2 ∈ Finset.Ico 2 9 := by simp
  have v00 : I1BLtVanish i1BLtE00 := .of_inf (lE (lE i1BLtA_letters))
    (fun l hl _ _ _ _ => i1BZero_sound (i1BLtE00_strip.2 l (mem hl)))
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound i1BLtE00_strip.1)
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound (i1BLtE00_strip.2 2 m2)) h00
  have v0 : I1BLtVanish i1BLtE0 := .of_inf (lE i1BLtA_letters)
    (fun l hl _ _ _ _ => i1BZero_sound (i1BLtE0_strip l (mem hl))) v00
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound (i1BLtE0_strip 2 m2)) h0
  have v1 : I1BLtVanish i1BLtE1 := .of_inf i1BLtA_letters.strip
    (fun l hl _ _ _ _ => i1BZero_sound (i1BLtE1_strip.2 l (mem hl)))
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound i1BLtE1_strip.1)
    (i1BLtVanish_of_zero fun _ _ _ _ => i1BZero_sound (i1BLtE1_strip.2 2 m2)) h1
  exact i1BLtA_mem (.of_inf i1BLtA_letters (fun l hl _ _ _ _ => i1BZero_sound (i1BLtA_strip l hl))
    v0 v1 hA) v0 v1 v00

end QED.ThreeLoopE

end
