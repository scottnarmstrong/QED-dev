/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordInf
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Words on a finite interval as words on the half-line

For `a > 0` the map `r ↦ a r / (1 + r)` sends `(0, ∞)` to `(0, a)`. It turns the kernel of a letter
`c > 0` into the kernel of `c / (a + c)` minus the kernel of `1`, and the kernel `(u - a)⁻¹` into
minus the kernel of `1`. All new letters are positive. So a word on `(0, a)`, also with the
vanishing letter `u - a` in front, is an integer combination `mwordMoeb` of words with positive
letters on the half-line.
-/

@[expose] public section

open Set Filter Polynomial Real
open scoped Topology

namespace QED.Polylog

/-- Value of a formal combination of words. -/
noncomputable def mwordComb (L : List (ℤ × List ℝ)) (F : List ℝ → ℝ) : ℝ :=
  (L.map fun p => (p.1 : ℝ) * F p.2).sum

/-- The word `w` on `(0, a)` in the variable `r` with `u = a r / (1 + r)`. -/
noncomputable def mwordMoeb (a : ℝ) : List ℝ → List (ℤ × List ℝ)
  | [] => [(1, [])]
  | c :: w => (mwordMoeb a w).map (fun p => (p.1, c / (a + c) :: p.2)) ++
      (mwordMoeb a w).map fun p => (-p.1, 1 :: p.2)

variable {a : ℝ} {w : List ℝ}

theorem mwordComb_cons (a c : ℝ) (w : List ℝ) (F : List ℝ → ℝ) :
    mwordComb (mwordMoeb a (c :: w)) F =
      mwordComb (mwordMoeb a w) (fun v => F (c / (a + c) :: v)) -
        mwordComb (mwordMoeb a w) fun v => F (1 :: v) := by
  simp only [mwordComb, mwordMoeb, List.map_append, List.sum_append, List.map_map]
  rw [sub_eq_add_neg]
  congr 1
  generalize mwordMoeb a w = L
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
    rw [ih]; push_cast; ring

theorem mwordMoeb_nonneg (ha : 0 < a) (hw : ∀ r ∈ w, 0 < r) :
    ∀ p ∈ mwordMoeb a w, ∀ r ∈ p.2, 0 ≤ r := by
  induction w with
  | nil => simp [mwordMoeb]
  | cons c w ih =>
    have hc := hw c List.mem_cons_self
    have ih := ih fun r hr => hw r (List.mem_cons_of_mem _ hr)
    intro p hp
    simp only [mwordMoeb, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> intro r hr <;>
      rcases List.mem_cons.1 hr with rfl | hr
    · positivity
    · exact ih q hq r hr
    · exact zero_le_one
    · exact ih q hq r hr

theorem mwordComb_reg {l : Filter ℝ} {F : List ℝ → ℝ → ℝ} {A : List ℝ → ℝ}
    {L : List (ℤ × List ℝ)} (h : ∀ p ∈ L, MwordReg l (F p.2) (A p.2)) :
    MwordReg l (fun x => mwordComb L fun v => F v x) (mwordComb L A) :=
  mwordReg_sum L (F := fun p x => (p.1 : ℝ) * F p.2 x) fun p hp => (h p hp).const_mul _

/-- Derivative of a combination of words with the same first letter. -/
theorem mwordComb_hasDerivAt {L : List (ℤ × List ℝ)} {b x : ℝ} (hb : 0 ≤ b) (hx : 0 < x)
    (hL : ∀ p ∈ L, ∀ r ∈ p.2, 0 ≤ r) :
    HasDerivAt (fun x => mwordComb L fun v => mword (b :: v) x)
      ((x + b)⁻¹ * mwordComb L fun v => mword v x) x := by
  induction L with
  | nil => simpa [mwordComb] using hasDerivAt_const x (0 : ℝ)
  | cons p L ih =>
    simp only [mwordComb, List.map_cons, List.sum_cons] at ih ⊢
    have h1 : ∀ r ∈ b :: p.2, 0 ≤ r := by
      simpa [hb] using hL p List.mem_cons_self
    refine (((mword_hasDerivAt h1 hx).const_mul (p.1 : ℝ)).add
      (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))).congr_deriv ?_
    ring

/-- A word without zero letters is `O(x ^ (1/4))` at `0`, also after a substitution. -/
theorem mwordK_comp_reg_zero {B : ℝ} (hB : 0 < B) {v : List ℝ} (hv : ∀ r ∈ v, 0 < r ∨ r ≤ -B)
    (hne : v ≠ []) {φ : ℝ → ℝ} (h0 : ∀ x > 0, 0 < φ x)
    (h2 : ∀ x > 0, φ x ≤ B * x) : MwordReg (𝓝[>] 0) (fun x => mword v (φ x)) 0 := by
  have hv0 : ∀ r ∈ v, r ≠ 0 := fun r hr => (hv r hr).elim ne_of_gt fun h => by linarith
  obtain ⟨m, hm, hmv⟩ : ∃ m, 0 < m ∧ ∀ r ∈ v, m ≤ |r| := by
    clear hv hne
    induction v with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons r v ih =>
      obtain ⟨m, hm, h⟩ := ih fun s hs => hv0 s (List.mem_cons_of_mem _ hs)
      refine ⟨min m |r|, lt_min hm (abs_pos.2 (hv0 r List.mem_cons_self)), fun s hs => ?_⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h s hs)
  obtain ⟨a, v, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hz : ¬MwordZeros (0 : ℝ) (a :: v) := fun h =>
    hv0 a List.mem_cons_self (h a List.mem_cons_self)
  set μ := min 1 (min m B / 2) with hμ
  have hmB : 0 < min m B := lt_min hm hB
  have hμ0 : 0 < μ := lt_min one_pos (half_pos hmB)
  set b := min m B / 2 with hb
  have hb0 : 0 < b := half_pos hmB
  have hbm : 2 * b ≤ m := by rw [hb]; linarith [min_le_left m B]
  obtain ⟨C, hC, hbd⟩ := mwordK_bound (α := ℝ) (a :: v).length (ε := 1 / 4) (κ := 1)
    (by norm_num) le_rfl le_rfl
  have hK (x : ℝ) (hx : x ≤ b) : MwordBdd mwordKernel 0 1 μ x (a :: v) := by
    refine fun r hr => ⟨fun h t => by simp [mwordKernel, h], fun _ t ht => ?_⟩
    have ht1 : t ≤ b := ht.2.trans hx
    have h3 : b ≤ |t + r| := by
      have h5 : |r| - |t| ≤ |r + t| := by simpa using abs_sub_abs_le_abs_sub r (-t)
      rw [abs_of_pos ht.1, add_comm r t] at h5
      linarith [hmv r hr]
    rw [one_mul, mwordKernel, abs_inv]
    refine le_min (inv_anti₀ hμ0 ((min_le_right _ _).trans h3)) (inv_anti₀ ht.1 (ht1.trans h3))
  refine mwordReg_of_le_zero (g := fun _ => 0) (δ := 1 / 4)
    (A := C * μ ^ (-(2 * (1 / 4) : ℝ)) * B ^ (1 / 4 : ℝ)) (by norm_num) ?_ (mwordReg_const _ 0)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hb0 hB)] with x hx
  have h3 : φ x ≤ b := (h2 x hx.1).trans (by have := (lt_div_iff₀ hB).1 hx.2; linarith)
  rw [sub_zero]
  refine ((hbd mwordKernel 0 (a :: v) rfl μ (φ x) hμ0 (min_le_left _ _) (h0 x hx.1)
    (hK _ h3)).2.1 hz).trans ?_
  rw [mul_assoc _ (B ^ _), ← mul_rpow hB.le hx.1.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (h0 x hx.1).le (h2 x hx.1) (by norm_num))
    (by positivity)

theorem moeb_pos (ha : 0 < a) : ∀ x > 0, 0 < a * x / (1 + x) := fun x hx => by positivity

theorem moeb_lt (ha : 0 < a) : ∀ x > 0, a * x / (1 + x) < a := fun x hx => by
  rw [div_lt_iff₀ (by linarith)]; nlinarith

theorem moeb_le (ha : 0 < a) : ∀ x > 0, a * x / (1 + x) ≤ a * x := fun x hx =>
  div_le_self (by positivity) (by linarith)

theorem moeb_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => a * x / (1 + x)) (a / (1 + x) ^ 2) x := by
  have h : 1 + x ≠ 0 := by linarith
  refine (((hasDerivAt_id x).const_mul a).div ((hasDerivAt_id x).const_add 1) h).congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem moeb_tendsto (a : ℝ) : Tendsto (fun x => a * x / (1 + x)) atTop (𝓝 a) := by
  have h : Tendsto (fun x : ℝ => a - a / (1 + x)) atTop (𝓝 (a - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
      tendsto_id))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have : 1 + x ≠ 0 := by linarith
  field_simp
  ring

/-- **A word on `(0, a)` in positive letters on the half-line.** -/
theorem mword_moeb (ha : 0 < a) (hw : ∀ r ∈ w, 0 < r) {x : ℝ} (hx : 0 < x) :
    mword w (a * x / (1 + x)) = mwordComb (mwordMoeb a w) fun v => mword v x := by
  induction w generalizing x with
  | nil => simp [mwordMoeb, mwordComb, mword]
  | cons c w ih =>
    have hc := hw c List.mem_cons_self
    have hw' : ∀ r ∈ w, 0 < r := fun r hr => hw r (List.mem_cons_of_mem _ hr)
    have hn := mwordMoeb_nonneg ha hw'
    have h0 := mwordK_comp_reg_zero ha (fun r hr => Or.inl (hw r hr)) (List.cons_ne_nil c w)
      (moeb_pos ha) (moeb_le ha)
    refine mword_eq_of_deriv (B := x + 1) (c := 0)
      (f := fun y => mword (c :: w) (a * y / (1 + y)))
      (g := fun y => mwordComb (mwordMoeb a (c :: w)) fun v => mword v y)
      (d := fun y => ((y + c / (a + c))⁻¹ - (y + 1)⁻¹) *
        mwordComb (mwordMoeb a w) fun v => mword v y)
      (fun y hy => ?_) (fun y hy => ?_) h0 ?_ ⟨hx, by linarith⟩
    · have hy0 := hy.1
      refine ((mword_hasDerivAt (fun r hr => (hw r hr).le) (moeb_pos ha y hy0)).comp y
        (moeb_hasDerivAt hy0)).congr_deriv ?_
      rw [ih hw' hy0]
      have h1 : 1 + y ≠ 0 := by linarith
      have h2 : a + c ≠ 0 := by linarith
      have h3 : a * y + c * (1 + y) ≠ 0 := by positivity
      have h4 : y * (a + c) + c ≠ 0 := by positivity
      have h5 : y + 1 ≠ 0 := by linarith
      have h6 : (a * y / (1 + y) + c)⁻¹ = (1 + y) / (a * y + c * (1 + y)) := by
        rw [div_add' _ _ _ h1, inv_div]
      have h7 : (y + c / (a + c))⁻¹ = (a + c) / (y * (a + c) + c) := by
        rw [add_div' _ _ _ h2, inv_div]
      rw [h6, h7]
      have h8 : (1 + y) / (a * y + c * (1 + y)) * (a / (1 + y) ^ 2) =
          (a + c) / (y * (a + c) + c) - (y + 1)⁻¹ := by
        rw [show y * (a + c) + c = a * y + c * (1 + y) by ring, add_comm y 1]
        field_simp
        ring
      rw [← h8]
      ring
    · refine ((mwordComb_hasDerivAt (b := c / (a + c)) (by positivity) hy.1 hn).sub
        (mwordComb_hasDerivAt zero_le_one hy.1 hn)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => mwordComb_cons a c w _) |>.congr_deriv ?_
      ring
    · have h := mwordComb_reg (l := 𝓝[>] 0) (F := mword) (A := fun v => if v = [] then 1 else 0)
        (L := mwordMoeb a (c :: w)) fun p hp => mword_reg_zero (mwordMoeb_nonneg ha hw p hp)
      have e : mwordComb (mwordMoeb a (c :: w)) (fun v => if v = [] then (1 : ℝ) else 0) = 0 := by
        rw [mwordComb_cons]; simp
      rwa [e] at h

/-- **The value at the end point `a`.** -/
theorem mword_eq_moeb (ha : 0 < a) (hw : ∀ r ∈ w, 0 < r) :
    mword w a = mwordComb (mwordMoeb a w) mwordInf := by
  have h := mwordComb_reg (l := atTop) (F := mword) (A := mwordInf) (L := mwordMoeb a w)
    fun p hp => mword_reg_atTop (mwordMoeb_nonneg ha hw p hp)
  refine h.eq_of_tendsto_atTop ?_
  have hc : ContinuousAt (mword w) a :=
    (mword_continuousOn fun r hr => (hw r hr).le).continuousAt (Ioi_mem_nhds ha)
  refine (hc.tendsto.comp (moeb_tendsto a)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact mword_moeb ha hw hx

end QED.Polylog
