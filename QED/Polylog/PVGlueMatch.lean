/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVGlue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Continued words on the two sides of a root

`MwordMatch b f`: `f (b + ε)` and `f (b - ε)` have expansions in powers of `log ε` with the same
constant term. This is stable under sums and products.
`mwordGlue_match`: every word continued through the root `a` has this property at `a`, for any
position and number of the letters `-a`.
-/

@[expose] public section

open Set Filter Polynomial Real QED.ThreeLoopE
open scoped Topology

namespace QED.Polylog

variable {a c : ℝ} {w : List ℝ}

/-! ### Powers of the logarithm -/

/-- The word in the letter `c` with the logarithm `T`. -/
noncomputable def mwordPow (c T : ℝ) (w : List ℝ) : ℝ :=
  if MwordZeros c w then T ^ w.length / (w.length.factorial : ℝ) else 0

theorem mwordPow_hasDerivAt (c d : ℝ) (u : List ℝ) (T : ℝ) :
    HasDerivAt (fun T => mwordPow c T (d :: u)) ((if d = c then 1 else 0) * mwordPow c T u) T := by
  by_cases hd : d = c
  · by_cases hu : MwordZeros c u
    · simp only [mwordPow, mwordZeros_cons, hd, hu, and_self, ite_true, List.length_cons]
      refine ((hasDerivAt_pow (u.length + 1) T).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ]
      have : ((u.length.factorial : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    · simpa [mwordPow, mwordZeros_cons, hd, hu] using hasDerivAt_const T (0 : ℝ)
  · simpa [mwordPow, mwordZeros_cons, hd] using hasDerivAt_const T (0 : ℝ)

theorem mwordConv_pow_hasDerivAt (c d : ℝ) (G : List ℝ → ℝ) (w : List ℝ) (T : ℝ) :
    HasDerivAt (fun T => mwordConv (mwordPow c T) G (d :: w))
      ((if d = c then 1 else 0) * mwordConv (mwordPow c T) G w) T := by
  rw [← mwordConv_mul]
  refine ((mwordConv_hasDerivAt (w := w) (g := G) (F := fun T u => mwordPow c T (d :: u))
    fun u _ _ => mwordPow_hasDerivAt c d u T).const_add (G (d :: w))).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
  simp [mwordConv, mwordPow]

theorem mwordConv_pow_zero (c : ℝ) (G : List ℝ → ℝ) (w : List ℝ) :
    mwordConv (mwordPow c 0) G w = G w := by
  rw [mwordConv_first fun u _ _ hu => by simp [mwordPow, List.length_eq_zero_iff.not.2 hu]]
  simp [mwordPow]

/-- Functions of `T` with this derivative rule are products with powers of the logarithm. -/
theorem mwordConv_pow_unique {H : ℝ → List ℝ → ℝ} {c : ℝ} (hn : ∀ T, H T [] = H 0 [])
    (h : ∀ T d u, HasDerivAt (fun T => H T (d :: u)) ((if d = c then 1 else 0) * H T u) T)
    (T : ℝ) (w : List ℝ) : H T w = mwordConv (mwordPow c T) (H 0) w := by
  induction w generalizing T with
  | nil => simp [mwordConv, mwordPow, hn T]
  | cons d w ih =>
    have h1 (x : ℝ) : HasDerivAt (fun T => H T (d :: w) - mwordConv (mwordPow c T) (H 0) (d :: w))
        0 x := ((h x d w).sub (mwordConv_pow_hasDerivAt c d (H 0) w x)).congr_deriv (by rw [ih]; ring)
    have h2 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt) (fun x => (h1 x).deriv) T 0
    simp only [mwordConv_pow_zero, sub_self] at h2
    exact sub_eq_zero.1 h2

theorem mwordConv_assoc (f g h : List ℝ → ℝ) (w : List ℝ) :
    mwordConv (mwordConv f g) h w = mwordConv f (mwordConv g h) w := by
  induction w generalizing f g with
  | nil => simp only [mwordConv]; ring
  | cons d w ih =>
    have e : (fun u => mwordConv f g (d :: u)) =
        fun u => mwordConv (fun u => f (d :: u)) g u + f [] * g (d :: u) := by
      funext u; rw [mwordConv, add_comm]
    rw [mwordConv, e, mwordConv_add_mul, ih, mwordConv, mwordConv, mwordConv]
    ring

/-! ### The two sides -/

/-- Expansion of the words of the left half at infinity. -/
theorem mwordMoebV_asym_eval (a : ℝ) (Y : ℝ) (w : List ℝ) :
    (mwordCombAsym (mwordMoebV a w) id).eval Y =
      mwordConv (mwordPow (-a) (-Y)) (mwordVal a) w := by
  have h := mwordConv_pow_unique (c := -a)
    (H := fun T w => (mwordCombAsym (mwordMoebV a w) id).eval (-T))
    (fun T => by simp [mwordMoebV, mwordCombAsym, mwordAsym]) (fun T d u => ?_) (-Y) w
  · simp only [neg_neg, neg_zero, ← coeff_zero_eq_eval_zero] at h
    rw [h]
    congr 1
    funext v
    rw [mwordCombAsym_coeff]; rfl
  · have e : derivative (mwordCombAsym (mwordMoebV a (d :: u)) id) =
        C (-(if d = -a then 1 else 0)) * mwordCombAsym (mwordMoebV a u) id := by
      ext n
      rw [coeff_derivative, mwordMoebV_asym_succ, coeff_C_mul]
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      by_cases hd : d = -a
      · rw [ite_eq_left hd, ite_eq_left (by linarith)]; field_simp
      · rw [ite_eq_right hd, ite_eq_right fun h => hd (by linarith)]; simp
    have h1 := ((mwordCombAsym (mwordMoebV a (d :: u)) id).hasDerivAt (-T)).comp T (hasDerivAt_neg T)
    refine h1.congr_deriv ?_
    rw [e, eval_mul, eval_C]; ring

/-- The left side of the root. -/
theorem mword_left_reg (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) :
    MwordReg (𝓝[>] 0) (fun ε => mword w (a - ε)) (mwordAt a w) := by
  let x : ℝ → ℝ := fun ε => (a - ε) / ε
  have hx : Tendsto x (𝓝[>] 0) atTop := by
    refine Tendsto.pos_mul_atTop ha ?_ tendsto_inv_nhdsGT_zero
    exact ((continuous_const.sub continuous_id).tendsto' 0 a (sub_zero a)).mono_left
      nhdsWithin_le_nhds
  have hla : HasDerivAt (fun ε => log (a - ε)) (-1 / (a - 0)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_sub a).log (by simpa using ha.ne')
  have hlog : ∀ᶠ ε in 𝓝[>] (0 : ℝ), log (x ε) = log (a - ε) - log ε := by
    filter_upwards [Ioo_mem_nhdsGT ha] with ε h
    exact log_div (sub_pos.2 h.2).ne' h.1.ne'
  -- an expansion at infinity gives an expansion in `ε`
  have comp {F : ℝ → ℝ} {P : ℝ[X]} (h : I4OuterLogExpansion atTop F P) :
      MwordReg (𝓝[>] 0) (fun ε => F (x ε)) (P.eval (log a)) := by
    have h0 : MwordReg (𝓝[>] 0) (fun ε => F (x ε) - P.eval (log (x ε))) 0 := by
      refine ⟨0, coeff_zero 0, fun n => ?_⟩
      have h1 := ((h n).comp hx).abs.mul_const ((2 : ℝ) ^ n)
      rw [abs_zero, zero_mul] at h1
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [nhdsWithin_le_nhds (hla.continuousAt.abs.tendsto.eventually_lt_const
        (lt_add_one _)), (tendsto_log_atTop.comp hx).eventually_ge_atTop (|log (a - 0)| + 1),
        hlog] with ε h3 h4 h5
      have h7 : |log ε| ≤ |log (x ε)| * 2 := by
        have := abs_sub (log (a - ε)) (log (x ε))
        have := le_abs_self (log (x ε))
        simp only [Function.comp_apply] at h4
        rw [show log ε = log (a - ε) - log (x ε) by rw [h5]; ring]; linarith
      simp only [eval_zero, sub_zero, norm_mul, norm_pow, Real.norm_eq_abs, Function.comp_apply,
        abs_mul, abs_pow, mul_assoc, ← mul_pow]
      gcongr
    have h1 := (((mwordReg_of_hasDerivAt hla).sub (mwordReg_log _)).sub
      (mwordReg_const _ (log a)))
    simp only [sub_zero, sub_self] at h1
    have h2 := h0.add (h1.poly (P.comp (X + C (log a))))
    simp only [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add,
      sub_add_cancel] at h2
    refine h2.congr ?_
    filter_upwards [hlog] with ε h
    rw [h]; ring
  have h1 := mwordConv_reg (w := w) (l := 𝓝[>] (0 : ℝ))
    (F := fun ε u => mwordComb (mwordMoebV a u) fun v => mword v (x ε)) (G := fun _ => mwordTan a)
    (A := fun u => (mwordCombAsym (mwordMoebV a u) id).eval (log a)) (B := mwordTan a)
    fun u v huv => by
      refine (comp (F := fun x => mwordComb (mwordMoebV a u) fun v => mword v x) ?_).mul
        (mwordReg_const _ _)
      have hn := mwordMoebV_nonneg ha fun r hr => hw r (huv ▸ List.mem_append_left _ hr)
      generalize mwordMoebV a u = L at hn
      induction L with
      | nil => simpa [mwordComb, mwordCombAsym] using i4_outer_log_expansion_const atTop 0
      | cons p L ih =>
        simpa [mwordComb, mwordCombAsym] using i4_outer_log_expansion_add
          (i4_outer_log_expansion_mul (i4_outer_log_expansion_const atTop (p.1 : ℝ))
            (mword_expansion_atTop (hn p List.mem_cons_self)))
          (ih fun q hq => hn q (List.mem_cons_of_mem _ hq))
  rw [funext (mwordMoebV_asym_eval a (log a)), mwordConv_assoc] at h1
  refine h1.congr ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
  rw [mword_eq_cut hw ⟨sub_pos.2 hε.2, by linarith [hε.1]⟩, sub_sub_cancel]
  rfl

variable {P : ℝ → Prop} {E : Set ℝ} {R : List ℝ → ℝ → ℝ} {V : List ℝ → ℝ}

/-- The same regularized value on both sides of `b`. -/
def MwordMatch (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ A, MwordReg (𝓝[>] 0) (fun ε => f (b + ε)) A ∧ MwordReg (𝓝[>] 0) (fun ε => f (b - ε)) A

/-- **Matching at a root**, for any position and number of the letters `-a`. -/
theorem MwordCont.glue_match (h : MwordCont P E R V) (ha : 0 < a)
    (hw : ∀ r ∈ w, (0 ≤ r ∨ r ≤ -a) ∧ P (r + a)) : MwordMatch a (mwordGlue a R w) := by
  refine ⟨mwordAt a w, ?_, (mword_left_reg ha fun r hr => (hw r hr).1).congr ?_⟩
  · have h1 := mwordConv_reg (w := w) (F := fun ε u => R (u.map (· + a)) ε)
      (G := fun _ => mwordAt a) (A := fun u => if u = [] then 1 else 0) (B := mwordAt a)
      fun u v huv => by
        refine MwordReg.mul (.congr ?_ (h.near _ (map_letters huv fun r hr => (hw r hr).2)).symm)
          (mwordReg_const _ _)
        by_cases hz : MwordZeros 0 (u.map (· + a))
        · simpa only [List.map_eq_nil_iff] using mword_reg_zero fun r hr => (hz r hr).ge
        · obtain ⟨C, b, hb, hC⟩ := mword_small hz
          have hu : u ≠ [] := by rintro rfl; exact hz (by simp [MwordZeros])
          rw [ite_eq_right hu]
          refine mwordReg_of_le_zero (A := C) (δ := 1 / 4) (by norm_num) ?_ (mwordReg_const _ 0)
          filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
          simpa using hC ε hε
    rw [mwordConv_first fun u _ _ hu => ite_eq_right hu, ite_eq_left rfl, one_mul] at h1
    refine h1.congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [mwordGlue, ite_eq_right (not_lt.2 (by linarith [mem_Ioi.1 hε])), add_sub_cancel_left]
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [mwordGlue, ite_eq_left (by linarith [mem_Ioi.1 hε])]

end QED.Polylog
