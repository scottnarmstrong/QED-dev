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
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Continued words on the two sides of a root

`MwordMatch b f`: on the two sides of `b`, the functions `f (b + ε)` and `f (b - ε)` have the same
expansion in powers of `log ε`. This is stable under sums and products.
`mwordGlue_match`: every word continued through the root `a` has this property at `a`, for any
position and number of the letters `-a`.
-/

@[expose] public section

open Set Filter Polynomial Real QED.ThreeLoopE
open scoped Topology

namespace QED.Polylog

variable {a c : ℝ} {w : List ℝ}

/-- Negligible at `0` from the right against all powers of the logarithm. -/
def MwordNegl (f : ℝ → ℝ) : Prop := I4OuterLogExpansion (𝓝[>] 0) f 0

theorem MwordNegl.add {f g : ℝ → ℝ} (hf : MwordNegl f) (hg : MwordNegl g) :
    MwordNegl fun x => f x + g x := by simpa [MwordNegl] using i4_outer_log_expansion_add hf hg

theorem MwordNegl.mul {f g : ℝ → ℝ} {P : ℝ[X]} (hf : MwordNegl f)
    (hg : I4OuterLogExpansion (𝓝[>] 0) g P) : MwordNegl fun x => f x * g x := by
  simpa [MwordNegl] using i4_outer_log_expansion_mul hf hg

theorem MwordNegl.congr {f g : ℝ → ℝ} (hf : MwordNegl f) (h : f =ᶠ[𝓝[>] 0] g) : MwordNegl g :=
  i4_outer_log_expansion_congr hf h

theorem mwordNegl_of_le {f : ℝ → ℝ} {A δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ y in 𝓝[>] (0 : ℝ), |f y| ≤ A * y ^ δ) : MwordNegl f := by
  intro n
  have h1 : Tendsto (fun x => f x⁻¹ * log x ^ n) atTop (𝓝 0) := by
    refine mword_remainder_atTop (A := A) hδ ?_ n
    filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually h, eventually_gt_atTop 0] with x hx h0
    rwa [inv_rpow h0.le, ← rpow_neg h0.le] at hx
  have h2 := (h1.comp tendsto_inv_nhdsGT_zero).mul_const ((-1 : ℝ) ^ n)
  rw [zero_mul] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp_apply, inv_inv, log_inv, eval_zero, sub_zero]
  rw [mul_assoc, ← mul_pow]; simp

/-- Differences of deconcatenation products with the same right factor. -/
theorem mwordConv_negl {F F' : ℝ → List ℝ → ℝ} {G : List ℝ → ℝ}
    (h : ∀ u v, u ++ v = w → MwordNegl fun ε => F ε u - F' ε u) :
    MwordNegl fun ε => mwordConv (F ε) G w - mwordConv (F' ε) G w := by
  have h1 := mwordConv_rec (P := MwordNegl) (fun _ _ => MwordNegl.add) (w := w)
    (F := fun ε u => F ε u + -1 * F' ε u) (G := fun _ => G) fun u v huv =>
      ((h u v huv).mul (i4_outer_log_expansion_const _ (G v))).congr
        (Eventually.of_forall fun ε => by simp only; ring)
  exact h1.congr (Eventually.of_forall fun ε => by simp only [mwordConv_add_mul]; ring)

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
  rw [mwordConv_first fun u _ _ hu => ?_]
  · simp [mwordPow]
  · have : u.length ≠ 0 := fun h => hu (List.length_eq_zero_iff.1 h)
    simp [mwordPow, this]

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

theorem mwordConv_pow_add (c S T : ℝ) (G : List ℝ → ℝ) (w : List ℝ) :
    mwordConv (mwordPow c (S + T)) G w = mwordConv (mwordPow c S) (mwordConv (mwordPow c T) G) w := by
  have h := mwordConv_pow_unique (c := c) (H := fun S w => mwordConv (mwordPow c (S + T)) G w)
    (fun S => by simp [mwordConv, mwordPow])
    (fun S d u => (mwordConv_pow_hasDerivAt c d G u (S + T)).comp_add_const S T) S w
  simpa using h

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

theorem mwordConv_pow_poly (c : ℝ) (G : List ℝ → ℝ) (w : List ℝ) :
    ∃ P : ℝ[X], ∀ T, mwordConv (mwordPow c T) G w = P.eval T := by
  refine mwordConv_rec (P := fun f : ℝ → ℝ => ∃ P : ℝ[X], ∀ T, f T = P.eval T) ?_
    (G := fun _ => G) fun u v _ => ?_
  · rintro F G ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P + Q, fun T => by simp only [eval_add, hP, hQ]⟩
  · by_cases hu : MwordZeros c u
    · exact ⟨C (G v / (u.length.factorial : ℝ)) * X ^ u.length, fun T => by
        simp [mwordPow, hu]; ring⟩
    · exact ⟨0, fun T => by simp [mwordPow, hu]⟩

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
theorem mword_left_negl (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r ∨ r ≤ -a) :
    MwordNegl fun ε => mword w (a - ε) - mwordConv (mwordPow (-a) (log ε)) (mwordAt a) w := by
  let x : ℝ → ℝ := fun ε => (a - ε) / ε
  have hx : Tendsto x (𝓝[>] 0) atTop := by
    refine Tendsto.pos_mul_atTop ha ?_ tendsto_inv_nhdsGT_zero
    exact ((continuous_const.sub continuous_id).tendsto' 0 a (sub_zero a)).mono_left
      nhdsWithin_le_nhds
  have hla : ContinuousAt (fun ε => log (a - ε)) 0 :=
    ContinuousAt.log (by fun_prop) (by simpa using ha.ne')
  -- negligible in `x` is negligible in `ε`
  have comp {F : ℝ → ℝ} {P : ℝ[X]} (h : I4OuterLogExpansion atTop F P) :
      MwordNegl fun ε => F (x ε) - P.eval (log (x ε)) := by
    intro n
    have h1 := ((h n).comp hx).abs.mul_const ((2 : ℝ) ^ n)
    rw [abs_zero, zero_mul] at h1
    refine squeeze_zero_norm' ?_ h1
    have h2 := hla.abs.tendsto.eventually_lt_const (lt_add_one _)
    filter_upwards [nhdsWithin_le_nhds h2, (tendsto_log_atTop.comp hx).eventually_ge_atTop
      (|log (a - 0)| + 1), Ioo_mem_nhdsGT ha] with ε h3 h4 h5
    have h6 : log ε = log (a - ε) - log (x ε) := by
      rw [log_div (sub_pos.2 h5.2).ne' h5.1.ne']; ring
    have h7 : |log ε| ≤ |log (x ε)| * 2 := by
      have := abs_sub (log (a - ε)) (log (x ε))
      have := le_abs_self (log (x ε))
      simp only [Function.comp_apply] at h4
      rw [h6]; linarith
    simp only [eval_zero, sub_zero, norm_mul, norm_pow, Real.norm_eq_abs, Function.comp_apply,
      abs_mul, abs_pow, mul_assoc, ← mul_pow]
    gcongr
  have h1 := mwordConv_negl (w := w) (G := mwordTan a)
    (F := fun ε u => mwordComb (mwordMoebV a u) fun v => mword v (x ε))
    (F' := fun ε u => (mwordCombAsym (mwordMoebV a u) id).eval (log (x ε))) fun u v huv => by
      refine comp (F := fun x => mwordComb (mwordMoebV a u) fun v => mword v x) ?_
      have hn := mwordMoebV_nonneg ha fun r hr => hw r (huv ▸ List.mem_append_left _ hr)
      generalize mwordMoebV a u = L at hn
      induction L with
      | nil => simpa [mwordComb, mwordCombAsym] using i4_outer_log_expansion_const atTop 0
      | cons p L ih =>
        simpa [mwordComb, mwordCombAsym] using i4_outer_log_expansion_add
          (i4_outer_log_expansion_mul (i4_outer_log_expansion_const atTop (p.1 : ℝ))
            (mword_expansion_atTop (hn p List.mem_cons_self)))
          (ih fun q hq => hn q (List.mem_cons_of_mem _ hq))
  have h2 : MwordNegl fun ε => mwordConv (mwordPow (-a) (log ε)) (fun v =>
      mwordConv (mwordPow (-a) (-log (a - ε))) (mwordLeft a) v - mwordAt a v) w := by
    refine mwordConv_rec (P := MwordNegl) (fun _ _ => MwordNegl.add)
      (F := fun ε => mwordPow (-a) (log ε)) (G := fun ε v =>
        mwordConv (mwordPow (-a) (-log (a - ε))) (mwordLeft a) v - mwordAt a v) fun u v _ => ?_
    obtain ⟨P, hP⟩ := mwordConv_pow_poly (-a) (mwordLeft a) v
    have hd : HasDerivAt (fun ε => P.eval (-log (a - ε)) - mwordAt a v)
        ((derivative P).eval (-log (a - 0)) * -(-1 / (a - 0))) 0 :=
      (((P.hasDerivAt _).comp 0 (((hasDerivAt_id (0 : ℝ)).const_sub a).log
        (by simpa using ha.ne')).neg).sub_const _)
    have h3 : MwordNegl fun ε => P.eval (-log (a - ε)) - mwordAt a v := by
      obtain ⟨K, hK⟩ := hd.isBigO_sub.bound
      refine mwordNegl_of_le (A := K) one_pos ?_
      have e : P.eval (-log (a - 0)) = mwordAt a v := by
        rw [sub_zero, ← hP]; rfl
      filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with y hy h0
      rw [e, sub_self, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (mem_Ioi.1 h0)] at hy
      rwa [rpow_one]
    have h4 : ∃ Q : ℝ[X], I4OuterLogExpansion (𝓝[>] 0) (fun ε => mwordPow (-a) (log ε) u) Q := by
      by_cases hu : MwordZeros (-a) u
      · obtain ⟨Q, -, hQ⟩ := ((mwordReg_log (𝓝[>] (0 : ℝ))).pow u.length).const_mul
          ((u.length.factorial : ℝ)⁻¹)
        exact ⟨Q, by simpa only [mwordPow, ite_eq_left hu, div_eq_inv_mul] using hQ⟩
      · exact ⟨_, by simpa only [mwordPow, ite_eq_right hu] using
          i4_outer_log_expansion_const _ 0⟩
    obtain ⟨Q, hQ⟩ := h4
    exact (h3.mul hQ).congr (Eventually.of_forall fun ε => by simp only [hP]; ring)
  refine (h1.add h2).congr ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
  have e1 : mword w (a - ε) = mwordCut a w (x ε) := by
    rw [mword_eq_cut hw ⟨sub_pos.2 hε.2, by linarith [hε.1]⟩, sub_sub_cancel]
  have e2 : -log (x ε) = log ε + -log (a - ε) := by
    rw [log_div (sub_pos.2 hε.2).ne' hε.1.ne']; ring
  have e3 : mwordConv (fun u => (mwordCombAsym (mwordMoebV a u) id).eval (log (x ε)))
      (mwordTan a) w = mwordConv (mwordPow (-a) (log ε))
        (mwordConv (mwordPow (-a) (-log (a - ε))) (mwordLeft a)) w := by
    rw [← mwordConv_pow_add, ← e2, show mwordLeft a = mwordConv (mwordVal a) (mwordTan a) from rfl,
      ← mwordConv_assoc]
    exact congrArg (mwordConv · _ w) (funext fun u => mwordMoebV_asym_eval a _ u)
  have e4 (f g h : List ℝ → ℝ) : mwordConv f (fun v => g v - h v) w =
      mwordConv f g w - mwordConv f h w := by
    clear h1 h2 e1 e3 hw
    induction w generalizing f with
    | nil => simp only [mwordConv]; ring
    | cons d w ih => simp only [mwordConv, ih]; ring
  rw [e1, e3, e4, mwordCut]
  ring

variable {P : ℝ → Prop} {E : Set ℝ} {R : List ℝ → ℝ → ℝ} {V : List ℝ → ℝ}

/-- The right side of the root. -/
theorem MwordCont.right_negl (h : MwordCont P E R V) (hw : ∀ r ∈ w, P (r + a)) :
    MwordNegl fun ε => mwordGlue a R w (a + ε) -
      mwordConv (mwordPow (-a) (log ε)) (mwordAt a) w := by
  refine (mwordConv_negl (w := w) (G := mwordAt a) (F := fun ε u => R (u.map (· + a)) ε)
    (F' := fun ε => mwordPow (-a) (log ε)) fun u v huv => ?_).congr ?_
  · have hn := h.near (u.map (· + a)) (map_letters huv hw)
    have hz : MwordZeros 0 (u.map (· + a)) ↔ MwordZeros (-a) u := by
      simp [MwordZeros, add_eq_zero_iff_eq_neg]
    by_cases hu : MwordZeros (-a) u
    · refine (i4_outer_log_expansion_const (𝓝[>] 0) 0 |> fun h => (by simpa [MwordNegl] using h :
        MwordNegl fun _ => 0)).congr ?_
      filter_upwards [hn] with ε hε
      rw [hε, mword, mwordK_of_zeros (hz.2 hu), mwordPow, ite_eq_left hu, List.length_map, sub_self]
    · obtain ⟨C, b, hb, hC⟩ := mword_small (mt hz.1 hu)
      refine mwordNegl_of_le (A := C) (δ := 1 / 4) (by norm_num) ?_
      filter_upwards [hn, Ioo_mem_nhdsGT hb] with ε hε hεb
      rw [hε, mwordPow, ite_eq_right hu, sub_zero]
      exact hC ε hεb
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [mwordGlue, ite_eq_right (not_lt.2 (by linarith [mem_Ioi.1 hε])), add_sub_cancel_left]

/-- The same expansion in `log |u - b|` on both sides of `b`. -/
def MwordMatch (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X], I4OuterLogExpansion (𝓝[>] 0) (fun ε => f (b + ε)) P ∧
    I4OuterLogExpansion (𝓝[>] 0) (fun ε => f (b - ε)) P

/-- **Matching at a root**, for any position and number of the letters `-a`. -/
theorem MwordCont.glue_match (h : MwordCont P E R V) (ha : 0 < a)
    (hw : ∀ r ∈ w, (0 ≤ r ∨ r ≤ -a) ∧ P (r + a)) : MwordMatch a (mwordGlue a R w) := by
  obtain ⟨Q, hQ⟩ := mwordConv_pow_poly (-a) (mwordAt a) w
  have key {f : ℝ → ℝ} (hf : MwordNegl fun ε => f ε -
      mwordConv (mwordPow (-a) (log ε)) (mwordAt a) w) : I4OuterLogExpansion (𝓝[>] 0) f Q :=
    fun n => (hf n).congr fun x => by simp only [hQ, eval_zero, sub_zero]
  refine ⟨Q, key (h.right_negl fun r hr => (hw r hr).2), key ?_⟩
  refine (mword_left_negl ha fun r hr => (hw r hr).1).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [mwordGlue, ite_eq_left (by linarith [mem_Ioi.1 hε])]

end QED.Polylog
