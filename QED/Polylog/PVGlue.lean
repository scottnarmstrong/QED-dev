/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVWord
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Words with vanishing letters in any position

A letter `-a` with `a > 0` vanishes at `u = a`. On `(0, a)` the substitution `u = a r / (1 + r)`
and on `(a, ∞)` the shift `u = a + r` give words without this letter. The two halves are matched
at `a` with `log |u - a|` replaced by `0`. The letter `-a` can occur at any position and any
number of times.

`MwordCont P E R V`: the functions `R w` on `(0, ∞)` continue the words with letters in `P`; the
derivative rule holds outside `E` and `V w` is the regularised value at `∞`.
`MwordCont.glue`: if `R` is such a continuation, so is `mwordGlue a R`, which allows the additional
letter `-a`. Two roots `b < a` are treated by a cut at `b` followed by a cut at `a - b`. At equal
roots there is one cut.

`MwordCont.glue_tendsto`, `MwordCont.glue_pole` describe the glued function at `a`.
-/

@[expose] public section

open Set Filter Polynomial Real
open scoped Topology

namespace QED.Polylog

variable {a : ℝ} {w : List ℝ}

/-! ### Formal combinations -/

theorem mwordComb_append (L L' : List (ℤ × List ℝ)) (F : List ℝ → ℝ) :
    mwordComb (L ++ L') F = mwordComb L F + mwordComb L' F := by
  simp [mwordComb]

theorem mwordComb_map (L : List (ℤ × List ℝ)) (f : List ℝ → List ℝ) (F : List ℝ → ℝ) :
    mwordComb (L.map fun p => (p.1, f p.2)) F = mwordComb L fun v => F (f v) := by
  simp [mwordComb, Function.comp_def]

theorem mwordComb_mul (L : List (ℤ × List ℝ)) (k : ℝ) (F : List ℝ → ℝ) :
    mwordComb L (fun v => k * F v) = k * mwordComb L F := by
  rw [mwordComb, mwordComb, ← List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left fun p _ => by ring

theorem mwordComb_map_neg (L : List (ℤ × List ℝ)) (f : List ℝ → List ℝ) (F : List ℝ → ℝ) :
    mwordComb (L.map fun p => (-p.1, f p.2)) F = -mwordComb L fun v => F (f v) := by
  rw [← neg_one_mul, ← mwordComb_mul]
  simp [mwordComb, Function.comp_def]

/-- The word `w` on `(0, a)` in the variable `r` with `u = a r / (1 + r)`; the letter `-a` is
allowed. -/
noncomputable def mwordMoebV (a : ℝ) : List ℝ → List (ℤ × List ℝ)
  | [] => [(1, [])]
  | c :: w => (if a + c = 0 then [] else (mwordMoebV a w).map fun p => (p.1, c / (a + c) :: p.2)) ++
      (mwordMoebV a w).map fun p => (-p.1, 1 :: p.2)

theorem mwordMoebV_cons (a c : ℝ) (w : List ℝ) (F : List ℝ → ℝ) :
    mwordComb (mwordMoebV a (c :: w)) F =
      (if a + c = 0 then 0 else mwordComb (mwordMoebV a w) fun v => F (c / (a + c) :: v)) -
        mwordComb (mwordMoebV a w) fun v => F (1 :: v) := by
  rw [mwordMoebV, mwordComb_append, mwordComb_map_neg _ (fun v => 1 :: v), sub_eq_add_neg]
  congr 1
  split_ifs
  · simp [mwordComb]
  · exact mwordComb_map _ (fun v => c / (a + c) :: v) F

theorem mwordMoebV_nonneg (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) :
    ∀ p ∈ mwordMoebV a w, ∀ r ∈ p.2, 0 ≤ r := by
  induction w with
  | nil => simp [mwordMoebV]
  | cons c w ih =>
    have ih := ih fun r hr => hw r (List.mem_cons_of_mem _ hr)
    intro p hp
    rw [mwordMoebV, List.mem_append] at hp
    rcases hp with hp | hp
    · split_ifs at hp with h
      · simp at hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        intro r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · rcases hw c List.mem_cons_self with h1 | h1
          · positivity
          · exact div_nonneg_of_nonpos (by linarith) (by linarith)
        · exact ih q hq r hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact zero_le_one
      · exact ih q hq r hr

/-- The kernel of the letter `c` in the variable `r`. -/
noncomputable def mwordKerV (a c x : ℝ) : ℝ :=
  (if a + c = 0 then 0 else (x + c / (a + c))⁻¹) - (x + 1)⁻¹

theorem mwordKerV_eq (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c ∨ c ≤ -a) {x : ℝ} (hx : 0 < x) :
    (a * x / (1 + x) + c)⁻¹ * (a / (1 + x) ^ 2) = mwordKerV a c x := by
  have h1 : 1 + x ≠ 0 := by linarith
  have h5 : x + 1 ≠ 0 := by linarith
  have h6 : (a * x / (1 + x) + c)⁻¹ = (1 + x) / (a * x + c * (1 + x)) := by
    rw [div_add' _ _ _ h1, inv_div]
  rw [h6, mwordKerV]
  split_ifs with h
  · obtain rfl : c = -a := by linarith
    rw [show a * x + -a * (1 + x) = -a by ring]
    field_simp
    ring
  · have h3 : a * x + c * (1 + x) ≠ 0 := by
      rcases hc with h0 | h0
      · positivity
      · have : c < -a := lt_of_le_of_ne h0 fun h' => h (by linarith)
        nlinarith
    rw [add_div' _ _ _ h, inv_div, show x * (a + c) + c = a * x + c * (1 + x) by ring,
      add_comm x 1, inv_eq_one_div, div_sub_div _ _ h3 h1, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero h3 (pow_ne_zero 2 h1)) (mul_ne_zero h3 h1)]
    ring

theorem mwordMoebV_hasDerivAt (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c ∨ c ≤ -a)
    (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => mwordComb (mwordMoebV a (c :: w)) fun v => mword v x)
      (mwordKerV a c x * mwordComb (mwordMoebV a w) fun v => mword v x) x := by
  have hn := mwordMoebV_nonneg ha hw
  simp only [mwordMoebV_cons, mwordKerV]
  have h2 := mwordComb_hasDerivAt zero_le_one hx hn
  split_ifs with h
  · exact (h2.const_sub 0).congr_deriv (by ring)
  · have h0 : 0 ≤ c / (a + c) := hc.elim (fun h1 => by positivity) fun h1 =>
      div_nonneg_of_nonpos (by linarith) (by linarith)
    exact ((mwordComb_hasDerivAt h0 hx hn).sub h2).congr_deriv (by ring)

/-! ### Behaviour at the base point -/

/-- A word with a nonzero letter is `O(x ^ (1/4))` at `0`, for any real letters. -/
theorem mword_small (hz : ¬MwordZeros 0 w) :
    ∃ C b : ℝ, 0 < b ∧ ∀ x ∈ Ioo 0 b, |mword w x| ≤ C * x ^ (1 / 4 : ℝ) := by
  obtain ⟨m, hm, hmw⟩ : ∃ m : ℝ, 0 < m ∧ ∀ r ∈ w, r ≠ 0 → m ≤ |r| := by
    clear hz
    induction w with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons r v ih =>
      obtain ⟨m, hm, h⟩ := ih
      by_cases hr : r = 0
      · exact ⟨m, hm, fun s hs h0 => (List.mem_cons.1 hs).elim (fun e => absurd (e.trans hr) h0)
          fun hs => h s hs h0⟩
      · refine ⟨min m |r|, lt_min hm (abs_pos.2 hr), fun s hs h0 => ?_⟩
        rcases List.mem_cons.1 hs with rfl | hs
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h s hs h0)
  obtain ⟨C, hC, hbd⟩ := mwordK_bound (α := ℝ) w.length (ε := 1 / 4) (κ := 1)
    (by norm_num) le_rfl le_rfl
  set μ := min 1 (m / 2) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (half_pos hm)
  refine ⟨C * μ ^ (-(2 * (1 / 4) : ℝ)), m / 2, half_pos hm, fun x hx => ?_⟩
  refine (hbd mwordKernel 0 w rfl μ x hμ0 (min_le_left _ _) hx.1 ?_).2.1 hz
  refine fun r hr => ⟨fun h t => by simp [mwordKernel, h], fun h0 t ht => ?_⟩
  have ht1 : t ≤ m / 2 := ht.2.trans hx.2.le
  have h3 : m / 2 ≤ |t + r| := by
    have h5 : |r| - |t| ≤ |r + t| := by simpa using abs_sub_abs_le_abs_sub r (-t)
    rw [abs_of_pos ht.1, add_comm r t] at h5
    linarith [hmw r hr h0]
  rw [one_mul, mwordKernel, abs_inv]
  exact le_min (inv_anti₀ hμ0 ((min_le_right _ _).trans h3)) (inv_anti₀ ht.1 (ht1.trans h3))

theorem mword_tendsto_zero' (hz : ¬MwordZeros 0 w) : Tendsto (mword w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, b, hb, h⟩ := mword_small hz
  have ht := (HPL.tendsto_rpow_nhdsGT_zero (r := 1 / 4) (by norm_num)).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [Ioo_mem_nhdsGT hb] with x hx using h x hx

/-- The value of a word at `a` from the powers of the logarithm at the base point. -/
noncomputable def mwordTan (a : ℝ) (w : List ℝ) : ℝ :=
  if MwordZeros 0 w then log a ^ w.length / (w.length.factorial : ℝ) else 0

@[simp] theorem mwordTan_nil (a : ℝ) : mwordTan a [] = 1 := by simp [mwordTan]

theorem mwordTan_cons (a : ℝ) {c : ℝ} (hc : c ≠ 0) (w : List ℝ) : mwordTan a (c :: w) = 0 := by
  simp [mwordTan, hc]

theorem mword_moeb_reg_zero (ha : 0 < a) (w : List ℝ) :
    MwordReg (𝓝[>] 0) (fun y => mword w (a * y / (1 + y))) (mwordTan a w) := by
  by_cases hz : MwordZeros 0 w
  · have h1 : MwordReg (𝓝[>] 0) (fun y => log (a * y / (1 + y))) (log a) := by
      have hd : HasDerivAt (fun y : ℝ => log (a / (1 + y))) (-1) 0 := by
        have h := ((hasDerivAt_const (0 : ℝ) a).div ((hasDerivAt_id (0 : ℝ)).const_add 1)
          (by simp)).log (by simpa using ha.ne')
        refine h.congr_deriv ?_
        simp [ha.ne']
      have h := (mwordReg_log (𝓝[>] (0 : ℝ))).add (mwordReg_of_hasDerivAt hd)
      simp only [add_zero, div_one, zero_add] at h
      refine h.congr ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy : 0 < y := hy
      rw [← log_mul hy.ne' (by positivity)]
      congr 1; ring
    have h := (h1.pow w.length).const_mul ((w.length.factorial : ℝ)⁻¹)
    rw [mwordTan, ite_eq_left hz, div_eq_inv_mul]
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp only [mword, mwordK_of_zeros hz, div_eq_inv_mul]
  · rw [mwordTan, ite_eq_right hz]
    obtain ⟨C, b, hb, h⟩ := mword_small hz
    refine mwordReg_of_le_zero (g := fun _ => 0) (δ := 1 / 4)
      (A := |C| * a ^ (1 / 4 : ℝ)) (by norm_num) ?_ (mwordReg_const _ 0)
    filter_upwards [Ioo_mem_nhdsGT (div_pos hb ha)] with y hy
    have h1 := moeb_pos ha y hy.1
    have h2 := moeb_le ha y hy.1
    have h3 : a * y < b := by have := (lt_div_iff₀ ha).1 hy.2; linarith
    rw [sub_zero, mul_assoc, ← mul_rpow ha.le hy.1.le]
    refine (h _ ⟨h1, h2.trans_lt h3⟩).trans ?_
    exact mul_le_mul (le_abs_self C) (rpow_le_rpow h1.le h2 (by norm_num)) (by positivity)
      (abs_nonneg C)

/-! ### The left half -/

/-- The word on `(0, a)` in the variable `r`. -/
noncomputable def mwordCut (a : ℝ) (w : List ℝ) (x : ℝ) : ℝ :=
  mwordConv (fun u => mwordComb (mwordMoebV a u) fun v => mword v x) (mwordTan a) w

/-- **A word on `(0, a)` on the half-line.** The letters are nonnegative or at most `-a`. -/
theorem mword_cut (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) {x : ℝ} (hx : 0 < x) :
    mword w (a * x / (1 + x)) = mwordCut a w x := by
  induction w generalizing x with
  | nil => simp [mwordCut, mwordConv, mwordMoebV, mwordComb, mword]
  | cons c w ih =>
    have hc := hw c List.mem_cons_self
    have hw' : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a := fun r hr => hw r (List.mem_cons_of_mem _ hr)
    refine mword_eq_of_deriv (B := x + 1) (c := mwordTan a (c :: w))
      (f := fun y => mword (c :: w) (a * y / (1 + y))) (g := mwordCut a (c :: w))
      (d := fun y => mwordKerV a c y * mwordCut a w y)
      (fun y hy => ?_) (fun y hy => ?_) (mword_moeb_reg_zero ha _) ?_ ⟨hx, by linarith⟩
    · have hy0 := hy.1
      refine ((mwordK_hasDerivAt (B := a) (fun c hc => mwordGood_real (hw c hc))
        ⟨moeb_pos ha y hy0, moeb_lt ha y hy0⟩).comp y (moeb_hasDerivAt hy0)).congr_deriv ?_
      rw [← ih hw' hy0, ← mwordKerV_eq ha hc hy0, mwordKernel]
      change _ * mword w _ * _ = _
      ring
    · rw [mwordCut, ← mwordConv_mul]
      have h := mwordConv_hasDerivAt (w := w) (F := fun y u => mwordComb (mwordMoebV a (c :: u))
        fun v => mword v y) (g := mwordTan a) fun u v h => mwordMoebV_hasDerivAt ha hc
          (fun r hr => hw' r (h ▸ List.mem_append_left _ hr)) hy.1
      refine (h.const_add (mwordTan a (c :: w))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      simp [mwordCut, mwordConv, mwordMoebV, mwordComb, mword]
    · have h := mwordConv_reg (l := 𝓝[>] 0) (w := c :: w)
        (F := fun y u => mwordComb (mwordMoebV a u) fun v => mword v y)
        (G := fun _ => mwordTan a) (A := fun u => if u = [] then 1 else 0) (B := mwordTan a)
        fun u v huv => ?_
      · rwa [mwordConv, ite_eq_left rfl, one_mul, show mwordConv (fun u : List ℝ =>
          if c :: u = [] then (1 : ℝ) else 0) (mwordTan a) w = 0 by
            simpa using mwordConv_mul 0 (fun _ : List ℝ => (0 : ℝ)) (mwordTan a) w, add_zero] at h
      · refine MwordReg.mul ?_ (mwordReg_const _ _)
        have h := mwordComb_reg (l := 𝓝[>] 0) (F := mword) (A := fun v => if v = [] then 1 else 0)
          (L := mwordMoebV a u) fun p hp => mword_reg_zero
            (mwordMoebV_nonneg ha (fun r hr => hw r (huv ▸ List.mem_append_left _ hr)) p hp)
        have e : mwordComb (mwordMoebV a u) (fun v => if v = [] then (1 : ℝ) else 0) =
            if u = [] then 1 else 0 := by
          cases u with
          | nil => simp [mwordMoebV, mwordComb]
          | cons d u => rw [mwordMoebV_cons]; simp [mwordComb]
        rwa [e] at h

/-! ### Values at the root -/

/-- Constant term at `a` with `log r → 0`, without the powers of `log a` of the base point. -/
noncomputable def mwordVal (a : ℝ) (w : List ℝ) : ℝ := mwordComb (mwordMoebV a w) mwordInf

/-- Constant term of the word at `a` from the left, with `log |1 - u / a|` replaced by `0`. -/
noncomputable def mwordLeft (a : ℝ) (w : List ℝ) : ℝ := mwordConv (mwordVal a) (mwordTan a) w

/-- Change from `log |1 - u / a|` to `log |u - a|`. -/
noncomputable def mwordTanV (a : ℝ) (w : List ℝ) : ℝ :=
  if MwordZeros (-a) w then (-log a) ^ w.length / (w.length.factorial : ℝ) else 0

/-- **The value of the word at `a`**, with `log |u - a|` replaced by `0`. -/
noncomputable def mwordAt (a : ℝ) (w : List ℝ) : ℝ := mwordConv (mwordTanV a) (mwordLeft a) w

theorem mwordConv_tendsto {F : ℝ → List ℝ → ℝ} {A G : List ℝ → ℝ} {l : Filter ℝ}
    (h : ∀ u v, u ++ v = w → Tendsto (fun x => F x u) l (𝓝 (A u))) :
    Tendsto (fun x => mwordConv (F x) G w) l (𝓝 (mwordConv A G w)) := by
  induction w generalizing F A with
  | nil => exact (h [] [] rfl).mul_const _
  | cons c w ih =>
    exact ((h [] (c :: w) rfl).mul_const _).add (ih (F := fun x u => F x (c :: u))
      (A := fun u => A (c :: u)) fun u v huv => h (c :: u) v (by rw [List.cons_append, huv]))

theorem mwordConv_add_mul (k : ℝ) (f f' g : List ℝ → ℝ) (w : List ℝ) :
    mwordConv (fun u => f u + k * f' u) g w = mwordConv f g w + k * mwordConv f' g w := by
  induction w generalizing f f' with
  | nil => simp only [mwordConv]; ring
  | cons c w ih => simp only [mwordConv, ih]; ring

theorem mwordConv_first {f g : List ℝ → ℝ} (h : ∀ u v, u ++ v = w → u ≠ [] → f u = 0) :
    mwordConv f g w = f [] * g w := by
  cases w with
  | nil => rfl
  | cons c w =>
    have e : mwordConv (fun u => f (c :: u)) g w = mwordConv (fun _ => (0 : ℝ) * 0) g w :=
      mwordConv_congr fun u v huv => by
        rw [h (c :: u) v (by rw [List.cons_append, huv]) (List.cons_ne_nil _ _)]
        ring
    rw [mwordConv, e, mwordConv_mul, zero_mul, add_zero]

theorem head_prefix {c : ℝ} {u v : List ℝ} (h : u ++ v = w) (hw : w.head? ≠ some c) :
    u.head? ≠ some c := by
  subst h
  cases u <;> simp_all

theorem mwordMoebV_asym_succ (a c : ℝ) (w : List ℝ) (n : ℕ) :
    (mwordCombAsym (mwordMoebV a (c :: w)) id).coeff (n + 1) = if a + c = 0 then
      -((mwordCombAsym (mwordMoebV a w) id).coeff n / (n + 1)) else 0 := by
  have h : (mwordComb (mwordMoebV a w) fun v => (mwordAsym v).coeff n / (n + 1)) =
      mwordComb (mwordMoebV a w) (fun v => (mwordAsym v).coeff n) / (n + 1) := by
    rw [div_eq_inv_mul, ← mwordComb_mul]
    simp only [div_eq_inv_mul]
  simp only [mwordCombAsym_coeff, id, mwordMoebV_cons, mwordAsym_coeff_succ, h]
  split_ifs <;> ring

theorem mwordMoebV_asym (hw : w.head? ≠ some (-a)) :
    mwordCombAsym (mwordMoebV a w) id = C (mwordVal a w) := by
  ext n
  rcases n with - | n
  · simp [mwordCombAsym_coeff, mwordVal]
    rfl
  · rw [coeff_C_succ]
    cases w with
    | nil => simp [mwordMoebV, mwordCombAsym, mwordAsym, coeff_one]
    | cons c w =>
      rw [mwordMoebV_asym_succ, ite_eq_right]
      exact fun h => hw (by simp; linarith)

theorem mwordMoebV_asym_pole (hw : w.head? ≠ some (-a)) :
    mwordCombAsym (mwordMoebV a (-a :: w)) id =
      C (mwordVal a (-a :: w)) - C (mwordVal a w) * X := by
  ext n
  rcases n with - | n
  · simp [mwordCombAsym_coeff, mwordVal]
    rfl
  · rw [mwordMoebV_asym_succ, mwordMoebV_asym hw, ite_eq_left (add_neg_cancel a)]
    rcases n with - | n <;> simp

theorem mwordCut_tendsto (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) (hd : w.head? ≠ some (-a)) :
    Tendsto (mwordCut a w) atTop (𝓝 (mwordLeft a w)) := by
  refine mwordConv_tendsto (F := fun x u => mwordComb (mwordMoebV a u) fun v => mword v x)
    fun u v h => ?_
  have h1 := mwordComb_tendsto (L := mwordMoebV a u) (f := id)
    (mwordMoebV_nonneg ha fun r hr => hw r (h ▸ List.mem_append_left _ hr))
  rw [mwordMoebV_asym (head_prefix h hd)] at h1
  simpa using h1.add_const (mwordVal a u)

theorem mwordCut_pole (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) (hd : w.head? ≠ some (-a)) :
    Tendsto (fun x => mwordCut a (-a :: w) x + mwordLeft a w * log x) atTop
      (𝓝 (mwordLeft a (-a :: w))) := by
  have ht := mwordTan_cons a (neg_ne_zero.2 ha.ne') w
  have h := mwordConv_tendsto (w := w) (l := atTop) (G := mwordTan a)
    (F := fun x u => (mwordComb (mwordMoebV a (-a :: u)) fun v => mword v x) +
      log x * mwordVal a u) (A := fun u => mwordVal a (-a :: u)) fun u v h => ?_
  · simp only [mwordConv_add_mul] at h
    rw [show mwordLeft a (-a :: w) = mwordConv (fun u => mwordVal a (-a :: u)) (mwordTan a) w by
      rw [mwordLeft, mwordConv, ht, mul_zero, zero_add]]
    refine h.congr fun x => ?_
    rw [mwordCut, mwordConv, ht, mul_zero, zero_add, mwordLeft]
    ring
  · have h1 := mwordComb_tendsto (L := mwordMoebV a (-a :: u)) (f := id)
      (mwordMoebV_nonneg ha fun r hr => (List.mem_cons.1 hr).elim (fun e => Or.inr e.le)
        fun hr => hw r (h ▸ List.mem_append_left _ hr))
    rw [mwordMoebV_asym_pole (head_prefix h hd)] at h1
    have h2 := h1.add_const (mwordVal a (-a :: u))
    rw [zero_add] at h2
    refine h2.congr fun x => ?_
    simp only [id, eval_sub, eval_mul, eval_C, eval_X]
    ring

theorem left_tendsto_atTop (ha : 0 < a) : Tendsto (fun u => u / (a - u)) (𝓝[<] a) atTop := by
  refine Tendsto.pos_mul_atTop ha (tendsto_id.mono_left nhdsWithin_le_nhds)
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
  · exact (Continuous.tendsto' (by fun_prop) a 0 (sub_self a)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 hu

theorem mword_eq_cut (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) {u : ℝ} (hu : u ∈ Ioo 0 a) :
    mword w u = mwordCut a w (u / (a - u)) := by
  have h4 : 0 < a - u := sub_pos.2 hu.2
  rw [← mword_cut (hu.1.trans hu.2) hw (div_pos hu.1 h4)]
  congr 1
  have h6 : 1 + u / (a - u) = a / (a - u) := by field_simp; ring
  have := hu.1.trans hu.2
  rw [h6]; field_simp

/-- A word that does not begin with `-a` converges at `a`. -/
theorem mword_left (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) (hd : w.head? ≠ some (-a)) :
    Tendsto (mword w) (𝓝[<] a) (𝓝 (mwordLeft a w)) := by
  refine ((mwordCut_tendsto ha hw hd).comp (left_tendsto_atTop ha)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with u hu using (mword_eq_cut hw hu).symm

theorem mword_left_pole (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) (hd : w.head? ≠ some (-a)) :
    Tendsto (fun u => mword (-a :: w) u - mwordLeft a w * log |u - a|) (𝓝[<] a)
      (𝓝 (mwordLeft a (-a :: w) - mwordLeft a w * log a)) := by
  have hc : Tendsto (fun u => mwordLeft a w * log u) (𝓝[<] a) (𝓝 (mwordLeft a w * log a)) :=
    ((continuousAt_log ha.ne').tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  refine (((mwordCut_pole ha hw hd).comp (left_tendsto_atTop ha)).sub hc).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with u hu
  have h4 : 0 < a - u := sub_pos.2 hu.2
  have hw' : ∀ r ∈ -a :: w, 0 ≤ r ∨ r ≤ -a := by simpa using hw
  rw [mword_eq_cut hw' hu, Function.comp_apply, log_div hu.1.ne' h4.ne', abs_sub_comm,
    abs_of_pos h4]
  ring

theorem mwordTanV_cons {c : ℝ} (hc : c ≠ -a) (w : List ℝ) : mwordTanV a (c :: w) = 0 := by
  simp [mwordTanV, hc]

theorem mwordAt_of_head (hd : w.head? ≠ some (-a)) : mwordAt a w = mwordLeft a w := by
  rw [mwordAt, mwordConv_first fun u v h hu => ?_]
  · simp [mwordTanV]
  · obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hu
    exact mwordTanV_cons (fun e => head_prefix h hd (by simp [e])) u

theorem mwordAt_pole (hd : w.head? ≠ some (-a)) :
    mwordAt a (-a :: w) = mwordLeft a (-a :: w) - mwordLeft a w * log a := by
  rw [mwordAt, mwordConv, mwordConv_first fun u v h hu => ?_]
  · simp [mwordTanV]; ring
  · obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil hu
    have hc : c ≠ -a := fun e => head_prefix h hd (by simp [e])
    simp [mwordTanV, hc]

@[simp] theorem mwordAt_nil (a : ℝ) : mwordAt a [] = 1 := by
  simp [mwordAt, mwordConv, mwordTanV, mwordLeft, mwordVal, mwordMoebV, mwordComb]

/-- Without the letter `-a` nothing happens at `a`. -/
theorem mwordAt_of_nonneg (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r) : mwordAt a w = mword w a := by
  have hd : w.head? ≠ some (-a) := fun h => by
    linarith [hw _ (List.mem_of_mem_head? h)]
  rw [mwordAt_of_head hd]
  exact tendsto_nhds_unique (mword_left ha (fun r hr => Or.inl (hw r hr)) hd)
    (((mword_continuousOn hw).continuousAt (Ioi_mem_nhds ha)).tendsto.mono_left nhdsWithin_le_nhds)

/-- The expansion at the base point, for letters that do not vanish on `(0, a)`. -/
theorem mword_reg_zero_any (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) :
    MwordReg (𝓝[>] 0) (mword w) (if w = [] then 1 else 0) :=
  mwordK_reg_zero ha fun r hr => mwordGood_real (hw r hr)

/-! ### Continuation through a root -/

/-- `R` continues the words with letters in `P` to `(0, ∞)`: the derivative rule holds outside
`E`, and `V` gives the regularised values at `∞`. -/
structure MwordCont (P : ℝ → Prop) (E : Set ℝ) (R : List ℝ → ℝ → ℝ) (V : List ℝ → ℝ) : Prop where
  nil : ∀ t, R [] t = 1
  near : ∀ w, (∀ r ∈ w, P r) → R w =ᶠ[𝓝[>] 0] mword w
  deriv : ∀ c w, (∀ r ∈ c :: w, P r) → ∀ t > 0, t ∉ E → HasDerivAt (R (c :: w))
    ((t + c)⁻¹ * R w t) t
  atTop : ∀ w, (∀ r ∈ w, P r) → MwordReg atTop (R w) (V w)

/-- Words without vanishing letters. -/
theorem mwordCont_mword : MwordCont (0 ≤ ·) ∅ mword mwordInf where
  nil t := by simp [mword]
  near _ _ := EventuallyEq.rfl
  deriv _ _ hw _ ht _ := mword_hasDerivAt hw ht
  atTop _ hw := mword_reg_atTop hw

/-- The continuation through the root `a`; `R` is used in the variable `u - a`. -/
noncomputable def mwordGlue (a : ℝ) (R : List ℝ → ℝ → ℝ) (w : List ℝ) (u : ℝ) : ℝ :=
  if u < a then mword w u else mwordConv (fun x => R (x.map (· + a)) (u - a)) (mwordAt a) w

/-- The regularised value at `∞` of the continuation. -/
noncomputable def mwordGlueInf (a : ℝ) (V : List ℝ → ℝ) (w : List ℝ) : ℝ :=
  mwordConv (fun x => V (x.map (· + a))) (mwordAt a) w

variable {P : ℝ → Prop} {E : Set ℝ} {R : List ℝ → ℝ → ℝ} {V : List ℝ → ℝ}

theorem map_letters {u v : List ℝ} (h : u ++ v = w) (hw : ∀ r ∈ w, P (r + a)) :
    ∀ r ∈ u.map (· + a), P r := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  exact hw s (h ▸ List.mem_append_left _ hs)

/-- **The cut at a root.** The word may contain the letter `-a` at any position, any number of
times, and every letter at most `-a` that `R` allows after the shift. -/
theorem MwordCont.glue (h : MwordCont P E R V) (ha : 0 < a) :
    MwordCont (fun c => (0 ≤ c ∨ c ≤ -a) ∧ P (c + a)) (insert a ((· + a) '' E))
      (mwordGlue a R) (mwordGlueInf a V) where
  nil u := by
    rw [mwordGlue]
    split_ifs
    · simp [mword]
    · simp [mwordConv, h.nil]
  near w hw := by
    filter_upwards [Ioo_mem_nhdsGT ha] with u hu using ite_eq_left hu.2
  deriv c w hw u hu hE := by
    rw [mem_insert_iff, not_or] at hE
    rcases lt_or_gt_of_ne hE.1 with hua | hua
    · have h1 := mwordK_hasDerivAt (B := a) (a := c) (w := w)
        (fun r hr => mwordGood_real (hw r hr).1) ⟨hu, hua⟩
      rw [mwordGlue, ite_eq_left hua]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hua] with x hx using ite_eq_left hx
    · have ht : 0 < u - a := sub_pos.2 hua
      have hE' : u - a ∉ E := fun h' => hE.2 ⟨u - a, h', sub_add_cancel u a⟩
      rw [mwordGlue, ite_eq_right (not_lt.2 hua.le), ← mwordConv_mul]
      have h1 := mwordConv_hasDerivAt (w := w) (g := mwordAt a) (x := u)
        (F := fun u x => R ((c :: x).map (· + a)) (u - a))
        (F' := fun x => (u + c)⁻¹ * R (x.map (· + a)) (u - a)) fun x y hxy => by
          have h2 := h.deriv (c + a) (x.map (· + a)) (map_letters (u := c :: x) (v := y)
            (by rw [List.cons_append, hxy]) fun r hr => (hw r hr).2) _ ht hE'
          rw [show u - a + (c + a) = u + c by ring] at h2
          exact h2.comp_sub_const u a
      refine (h1.const_add (mwordAt a (c :: w))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hua] with x hx
      rw [mwordGlue, ite_eq_right (not_lt.2 (le_of_lt hx)), mwordConv, List.map_nil, h.nil,
        one_mul]
  atTop w hw := by
    refine (mwordConv_reg (l := Filter.atTop) (w := w) (F := fun u x => R (x.map (· + a)) (u - a))
      (G := fun _ => mwordAt a) fun x y hxy => ((h.atTop _ (map_letters hxy fun r hr =>
        (hw r hr).2)).comp_sub a).mul (mwordReg_const _ _)).congr ?_
    filter_upwards [Filter.eventually_ge_atTop a] with u hu using (ite_eq_right (not_lt.2 hu)).symm

theorem right_tendsto (a : ℝ) : Tendsto (fun u => u - a) (𝓝[>] a) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_id.sub continuous_const).tendsto' a 0 (sub_self a)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 hu

/-- The words with a letter different from `-a` in front do not contribute at `a`. -/
theorem MwordCont.right_zero (h : MwordCont P E R V) {G : List ℝ → ℝ}
    (hw : ∀ r ∈ w, P (r + a)) {c : ℝ} (hc : P (c + a)) (hd : c = -a → w.head? ≠ some (-a)) :
    Tendsto (fun u => mwordConv (fun x => R ((c :: x).map (· + a)) (u - a)) G w -
      (if c = -a then G w * log |u - a| else 0)) (𝓝[>] a) (𝓝 0) := by
  have key (x y : List ℝ) (hxy : x ++ y = w) (hz : ¬MwordZeros 0 ((c :: x).map (· + a))) :
      Tendsto (fun u => R ((c :: x).map (· + a)) (u - a)) (𝓝[>] a) (𝓝 0) := by
    have hl : ∀ r ∈ (c :: x).map (· + a), P r :=
      map_letters (w := c :: w) (v := y) (by rw [List.cons_append, hxy]) fun r hr =>
        (List.mem_cons.1 hr).elim (fun e => e ▸ hc) (hw r)
    exact ((mword_tendsto_zero' hz).congr' (h.near _ hl).symm).comp (right_tendsto a)
  split_ifs with e
  · subst e
    have h0 : (fun u => R ([-a].map (· + a)) (u - a)) =ᶠ[𝓝[>] a] fun u => log |u - a| := by
      have h1 := (right_tendsto a).eventually (h.near [-a + a] (by simpa using hc))
      filter_upwards [h1] with u hu
      rw [List.map_singleton, hu, neg_add_cancel, log_abs]
      simp [mword, mwordK_of_zeros (show MwordZeros (0 : ℝ) [0] by simp [MwordZeros])]
    cases w with
    | nil =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h0] with u hu
      rw [mwordConv, hu]; ring
    | cons d w =>
      have hda : d ≠ -a := fun e => hd rfl (by simp [e])
      have h2 := mwordConv_tendsto (w := w) (l := 𝓝[>] a) (G := G) (A := fun _ => (0 : ℝ) * 0)
        (F := fun u x => R ((-a :: d :: x).map (· + a)) (u - a)) fun x y hxy => by
          rw [zero_mul]
          refine key (d :: x) y (by rw [List.cons_append, hxy]) fun hz => hda ?_
          have := hz (d + a) (by simp)
          linarith
      rw [mwordConv_mul, zero_mul] at h2
      refine h2.congr' ?_
      filter_upwards [h0] with u hu
      rw [mwordConv, hu]; ring
  · have h2 := mwordConv_tendsto (w := w) (l := 𝓝[>] a) (G := G) (A := fun _ => (0 : ℝ) * 0)
      (F := fun u x => R ((c :: x).map (· + a)) (u - a)) fun x y hxy => by
        rw [zero_mul]
        refine key x y hxy fun hz => e ?_
        have := hz (c + a) (by simp)
        linarith
    rw [mwordConv_mul, zero_mul] at h2
    simpa using h2

/-- A word that does not begin with `-a` has the limit `mwordAt a w` at `a`. -/
theorem MwordCont.glue_tendsto (h : MwordCont P E R V) (ha : 0 < a)
    (hw : ∀ r ∈ w, (0 ≤ r ∨ r ≤ -a) ∧ P (r + a)) (hd : w.head? ≠ some (-a)) :
    Tendsto (mwordGlue a R w) (𝓝[≠] a) (𝓝 (mwordAt a w)) := by
  rw [← Iio_union_Ioi, nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · rw [mwordAt_of_head hd]
    refine (mword_left ha (fun r hr => (hw r hr).1) hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (ite_eq_left hu).symm
  · cases w with
    | nil =>
      rw [mwordAt_nil]
      exact tendsto_const_nhds.congr fun u => ((h.glue ha).nil u).symm
    | cons c w =>
      have hc : c ≠ -a := fun e => hd (by simp [e])
      have h1 := (h.right_zero (G := mwordAt a) (fun r hr => (hw r (List.mem_cons_of_mem _ hr)).2)
        (hw c List.mem_cons_self).2 fun e => absurd e hc).const_add (mwordAt a (c :: w))
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [mwordGlue, ite_eq_right (not_lt.2 (le_of_lt hu)), mwordConv, List.map_nil, h.nil,
        ite_eq_right hc]
      ring

/-- A word with one letter `-a` in front has a logarithm at `a`, with residue `mwordAt a w`. -/
theorem MwordCont.glue_pole (h : MwordCont P E R V) (ha : 0 < a)
    (hw : ∀ r ∈ -a :: w, (0 ≤ r ∨ r ≤ -a) ∧ P (r + a)) (hd : w.head? ≠ some (-a)) :
    Tendsto (fun u => mwordGlue a R (-a :: w) u - mwordAt a w * log |u - a|) (𝓝[≠] a)
      (𝓝 (mwordAt a (-a :: w))) := by
  rw [← Iio_union_Ioi, nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · rw [mwordAt_pole hd, mwordAt_of_head hd]
    refine (mword_left_pole ha (fun r hr => (hw r (List.mem_cons_of_mem _ hr)).1) hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [mwordGlue, ite_eq_left (mem_Iio.1 hu)]
  · have h1 := (h.right_zero (G := mwordAt a) (fun r hr => (hw r (List.mem_cons_of_mem _ hr)).2)
      (hw _ List.mem_cons_self).2 fun _ => hd).const_add (mwordAt a (-a :: w))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [mwordGlue, ite_eq_right (not_lt.2 (le_of_lt hu)), mwordConv, List.map_nil, h.nil,
      ite_eq_left rfl]
    ring

/-- A logarithm of `R` at `t₀ > 0` gives a logarithm of the glued function at `t₀ + a`. -/
theorem mwordGlue_pole_right {t₀ : ℝ} (ht : 0 < t₀) {κ ℓ : List ℝ → ℝ}
    (h : ∀ x y, x ++ y = w → Tendsto (fun t => R (x.map (· + a)) t - κ x * log |t - t₀|) (𝓝[≠] t₀)
      (𝓝 (ℓ x))) :
    Tendsto (fun u => mwordGlue a R w u - mwordConv κ (mwordAt a) w * log |u - (t₀ + a)|)
      (𝓝[≠] (t₀ + a)) (𝓝 (mwordConv ℓ (mwordAt a) w)) := by
  have hs : Tendsto (fun u => u - a) (𝓝[≠] (t₀ + a)) (𝓝[≠] t₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.sub continuous_const).tendsto' _ _ (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu h'
      exact hu (by rw [mem_singleton_iff] at h' ⊢; linarith)
  have h1 := mwordConv_tendsto (w := w) (l := 𝓝[≠] (t₀ + a)) (G := mwordAt a) (A := ℓ)
    (F := fun u x => R (x.map (· + a)) (u - a) + -log |u - a - t₀| * κ x) fun x y hxy =>
      ((h x y hxy).comp hs).congr fun u => by simp only [Function.comp_apply]; ring
  refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show a < t₀ + a by linarith))] with u hu
  rw [mwordGlue, ite_eq_right (not_lt.2 (le_of_lt hu)), mwordConv_add_mul,
    show u - (t₀ + a) = u - a - t₀ by ring]
  ring

/-- Without the letter `-a` the glued function is the word. -/
theorem mwordGlue_of_nonneg (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r) {u : ℝ} (hu : u ≠ a) :
    mwordGlue a mword w u = mword w u := by
  rw [mwordGlue]
  split_ifs with h
  · rfl
  · have hx : 0 < u - a := sub_pos.2 (lt_of_le_of_ne (not_lt.1 h) hu.symm)
    have e := mword_add ha hw hx
    rw [sub_add_cancel] at e
    rw [e]
    refine mwordConv_congr fun x y hxy => ?_
    rw [mwordAt_of_nonneg ha fun r hr => hw r (hxy ▸ List.mem_append_right _ hr)]

end QED.Polylog
