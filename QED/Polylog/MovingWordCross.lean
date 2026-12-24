/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordChain
public import QED.Polylog.PVGlue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Fibration of a word across a root of a kernel

`MwordCross.fib_eq`: the expansion of `mwordInf (w.map (c · y))` holds, with the same formal sum,
behind a simple root `b` of a difference of two positive letters, if the words `G w` in the current
variable are continued with the same regularized value on both sides of `b`. The logarithm
`log |y - b|` is real on both sides: no `π ^ 2` term appears.
`MwordCont.glue_match`, `mwordCross_glue`: the words `mwordGlue b mword` satisfy the hypotheses, for
any position and number of the letters `-b`.
-/

@[expose] public section

open Set Filter Polynomial Real QED.ThreeLoopE QED.Polylog.HPL
open scoped Topology

namespace QED.Polylog

section Glue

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
        0 x := ((h x d w).sub (mwordConv_pow_hasDerivAt c d (H 0) w x)).congr_deriv
        (by rw [ih]; ring)
    have h2 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt)
      (fun x => (h1 x).deriv) T 0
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
    have h1 := ((mwordCombAsym (mwordMoebV a (d :: u)) id).hasDerivAt (-T)).comp T
      (hasDerivAt_neg T)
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

end Glue

open MwordTable MwordSum MwordFamily

section Match

variable {b B : ℝ} {f g d : ℝ → ℝ}

theorem MwordMatch.add (hf : MwordMatch b f) (hg : MwordMatch b g) :
    MwordMatch b fun y => f y + g y := by
  obtain ⟨_, h1, h2⟩ := hf
  obtain ⟨_, h3, h4⟩ := hg
  exact ⟨_, h1.add h3, h2.add h4⟩

theorem MwordMatch.mul (hf : MwordMatch b f) (hg : MwordMatch b g) :
    MwordMatch b fun y => f y * g y := by
  obtain ⟨_, h1, h2⟩ := hf
  obtain ⟨_, h3, h4⟩ := hg
  exact ⟨_, h1.mul h3, h2.mul h4⟩

theorem mwordMatch_const (b a : ℝ) : MwordMatch b fun _ => a :=
  ⟨a, mwordReg_const _ a, mwordReg_const _ a⟩

theorem mwordMatch_sum {β : Type*} (L : List β) {F : β → ℝ → ℝ}
    (h : ∀ q ∈ L, MwordMatch b (F q)) : MwordMatch b fun y => (L.map fun q => F q y).sum := by
  induction L with
  | nil => simpa using mwordMatch_const b 0
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h q List.mem_cons_self).add (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem mword_tendsto_left (b : ℝ) : Tendsto (fun ε => b - ε) (𝓝[>] 0) (𝓝[<] b) :=
  ((continuous_const.sub continuous_id).tendsto' 0 b (sub_zero b)).inf
    (tendsto_principal_principal.2 fun ε h => by simpa using h)

/-- **Continuation of an identity across `b`.** -/
theorem MwordMatch.eq_right (hf : MwordMatch b f) (hg : MwordMatch b g)
    (hf' : ∀ y ∈ Ioo b B, HasDerivAt f (d y) y) (hg' : ∀ y ∈ Ioo b B, HasDerivAt g (d y) y)
    (hl : ∀ᶠ y in 𝓝[<] b, f y = g y) {y : ℝ} (hy : y ∈ Ioo b B) : f y = g y := by
  obtain ⟨A, h1, h2⟩ := hf
  obtain ⟨A', h3, h4⟩ := hg
  have hA : A' = A := h4.unique_zero (h2.congr ((mword_tendsto_left b).eventually hl))
  have hm {t : ℝ} (ht : t ∈ Ioo 0 (B - b)) : b + t ∈ Ioo b B :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h5 := mword_eq_of_deriv (B := B - b) (d := fun t => d (b + t))
    (fun t ht => (hf' _ (hm ht)).comp_const_add b t)
    (fun t ht => (hg' _ (hm ht)).comp_const_add b t) h1 (hA ▸ h3)
    (show y - b ∈ Ioo 0 (B - b) from ⟨sub_pos.2 hy.1, by linarith [hy.2]⟩)
  simpa using h5

/-- Words in positive letters depend continuously on the letters, with a power rate. -/
theorem mwordInf_reg {ι : Type*} [DecidableEq ι] {o : ι} {e : ι → ℝ → ℝ} {k : ι → ℝ}
    {w : List ι} (h0 : ∀ y, e o y = 0) (hk0 : k o = 0) (hk : ∀ i ∈ w, i ≠ o → 0 < k i)
    (h : ∀ i ∈ w, i ≠ o → ∃ C, ∀ᶠ y in 𝓝[>] 0, |e i y - k i| ≤ C * y) :
    MwordReg (𝓝[>] 0) (fun y => mwordInf (w.map (e · y))) (mwordInf (w.map k)) := by
  let b : ι → Bool := fun i => decide (i ≠ o)
  have hs : ∃ m M N, MwordSplit e k b m M N w := by
    refine MwordSplit.of_forall fun i hi => ?_
    by_cases hi0 : i = o
    · subst hi0
      refine ⟨1, 1, 1, by norm_num, le_rfl, le_rfl, le_rfl, by simp [b], by simp [hk0],
        by simp [hk0], ?_⟩
      filter_upwards [mword_eventually_unit] with y hy
      simp [h0, hk0, hy.1.le]
    · obtain ⟨C, hC⟩ := h i hi hi0
      exact MwordSplit.of_lead (n := 0) (C := C) (hk i hi hi0) (by simpa using hC)
        (by simp [b, hi0]) (by simp)
  obtain ⟨m, M, N, hs⟩ := hs
  have hz {v : List ι} (hv : ∀ i ∈ v, b i = false) (y : ℝ) :
      mwordInf (v.map (e · y)) = if v = [] then 1 else 0 := by
    split_ifs with hn
    · simp [hn]
    · refine mwordInf_zeros (fun r hr => ?_) (by simpa using hn)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
      have : i = o := by simpa [b] using hv i hi
      rw [this, h0]
  have ht (y : ℝ) (v : List ι) : MwordSplit.tail e b y v = if v = [] then 1 else 0 := by
    rw [MwordSplit.tail]
    split_ifs with h1 h2 h2
    · rw [hz h1, ite_eq_left h2]
    · rw [hz h1, ite_eq_right h2]
    · simp [h2] at h1
    · rfl
  have hc (F : List ι → ℝ) (v : List ι) :
      mwordConv F (fun v => if v = [] then 1 else 0) v = F v := by
    induction v generalizing F with
    | nil => simp [mwordConv]
    | cons a v ih => simp [mwordConv, ih]
  have h1 := hs.inf_small (w := w) (fun v _ hb => by simpa only [hz hb] using mwordSlow_const _)
    fun i hi => hi
  simp only [funext (ht _), hc] at h1
  exact (mwordReg_const _ _).of_small h1

end Match

/-- Words `G` in the current variable behind a root `b` of a kernel, for the table `T`. -/
structure MwordBehind (T : MwordTable) (b B : ℝ) (c c' K : ℕ → ℝ → ℝ) (G : List ℕ → ℝ → ℝ) :
    Prop where
  /-- The kernels are continuous behind the root. -/
  ker : ∀ k, ContinuousOn (K k) (Ioo b B)
  /-- Logarithmic derivatives of differences. -/
  gap : ∀ p ∈ T.gaps, ∀ y ∈ Ioo b B,
    (p.2.2.map fun k => (k.2 : ℝ) * K k.1 y).sum * (c p.1 y - c p.2.1 y) =
      c' p.1 y - c' p.2.1 y
  /-- The empty word. -/
  nil : ∀ y, G [] y = 1
  /-- Derivative rule. -/
  word : ∀ k w, ∀ y ∈ Ioo b B, HasDerivAt (G (k :: w)) (K k y * G w y) y
  /-- The words match at `b`. -/
  glue : ∀ w, MwordMatch b (G w)

/-- The same with letters that stay positive behind the root. -/
structure MwordCross (T : MwordTable) (b B : ℝ) (c c' K : ℕ → ℝ → ℝ) (G : List ℕ → ℝ → ℝ) : Prop
    extends MwordBehind T b B c c' K G where
  /-- Letter `0` is the zero letter. -/
  zero : ∀ y, c 0 y = 0
  /-- Its derivative is `0`. -/
  zero' : ∀ y, c' 0 y = 0
  /-- The other letters are positive, also at `b`. -/
  pos : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ico b B, 0 < c i y
  /-- Derivatives of the letters, also at `b`. -/
  deriv : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ico b B, HasDerivAt (c i) (c' i y) y
  /-- The derivatives are continuous. -/
  cont : ∀ i, 0 < i → i < T.lead.length → ContinuousOn (c' i) (Ioo b B)

namespace MwordBehind

variable {T : MwordTable} {b B B₀ s : ℝ} {c c' K K₀ : ℕ → ℝ → ℝ} {G : List ℕ → ℝ → ℝ} {Λ : ℕ → ℝ}
  {y : ℝ}

theorem sum_hasDerivAt (h : MwordBehind T b B c c' K G) (hy : y ∈ Ioo b B) (a : ℕ)
    (L : List (List ℕ)) : HasDerivAt (fun t => (L.map fun w => G (a :: w) t).sum)
      (K a y * (L.map fun w => G w y).sum) y := by
  induction L with
  | nil => simpa using hasDerivAt_const y (0 : ℝ)
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((h.word a w y hy).add ih).congr_deriv (by ring)

/-- Shuffle products behind the root. -/
theorem mul_eq (h : MwordBehind T b B c c' K G) (hl : ∀ᶠ y in 𝓝[<] b, Mult (G · y)) :
    ∀ u v, ∀ y ∈ Ioo b B, G u y * G v y = ((shuffle u v).map (G · y)).sum
  | [], v, y, _ => by simp [h.nil]
  | a :: u, [], y, _ => by simp [h.nil]
  | a :: u, k :: v, y, hy => by
    refine MwordMatch.eq_right (b := b) (B := B) (f := fun y => G (a :: u) y * G (k :: v) y)
      (g := fun y => ((shuffle (a :: u) (k :: v)).map (G · y)).sum)
      (d := fun y => K a y * G u y * G (k :: v) y + G (a :: u) y * (K k y * G v y))
      ((h.glue _).mul (h.glue _)) (mwordMatch_sum _ fun w _ => h.glue w)
      (fun y hy => (h.word a u y hy).mul (h.word k v y hy)) (fun y hy => ?_)
      (hl.mono fun y hy => hy.mul _ _) hy
    have h1 := h.sum_hasDerivAt hy a (shuffle u (k :: v))
    have h2 := h.sum_hasDerivAt hy k (shuffle (a :: u) v)
    rw [← mul_eq h hl u (k :: v) y hy] at h1
    rw [← mul_eq h hl (a :: u) v y hy] at h2
    refine ((h1.add h2).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp only [shuffle_cons_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, Pi.add_apply]
termination_by u v => u.length + v.length

theorem value_match (h : MwordBehind T b B c c' K G) (S : MwordSum) :
    MwordMatch b fun y => S.value s Λ (G · y) :=
  mwordMatch_sum S (F := fun p y => poly s p.2 * keyValue Λ (G · y) p.1) fun _ _ =>
    (mwordMatch_const _ _).mul ((h.glue _).mul (mwordMatch_const _ _))

theorem value_hasDerivAt (h : MwordBehind T b B c c' K G) (hy : y ∈ Ioo b B) (S : MwordSum) :
    HasDerivAt (fun y => S.value s Λ (G · y))
      (S.value s Λ fun | [] => 0 | k :: w => K k y * G w y) y := by
  induction S with
  | nil => simpa using hasDerivAt_const y (0 : ℝ)
  | cons p S ih =>
    simp only [value_cons, keyValue]
    refine HasDerivAt.add (((?_ : HasDerivAt _ _ y).mul_const _).const_mul _) ih
    cases p.1.headD [] with
    | nil => exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq (.of_forall h.nil)
    | cons k w => exact h.word k w y hy

/-- Derivative of the deletions. -/
theorem deletions_value (Y : List ℕ → ℝ) (F : List ℕ → MwordSum) (w : List ℕ) :
    (deletions T F none [] w).value s Λ (fun | [] => 0 | k :: w => K k y * Y w) =
      mwordVar (fun i j => gapValue T K i j y) 0 (fun u => (F u).value s Λ Y) w := by
  set D : List ℕ → ℝ := fun | [] => 0 | k :: w => K k y * Y w with hD
  have push (k : ℕ) (m : ℤ) (S : MwordSum) :
      (S.push k m).value s Λ D = m * K k y * S.value s Λ Y := by
    induction S with
    | nil => simp [MwordSum.push]
    | cons p S ih =>
      simp only [MwordSum.push, List.map_cons, value_cons, poly_map_mul, keyValue,
        List.headD_cons, List.tail_cons] at ih ⊢
      rw [ih, hD]; ring
  have gap (m : ℤ) (S : MwordSum) (L : List (ℕ × ℤ)) : (gapTerms m S L).value s Λ D =
      m * (L.map fun k => (k.2 : ℝ) * K k.1 y).sum * S.value s Λ Y := by
    induction L with
    | nil => simp [gapTerms]
    | cons k L ih =>
      rw [gapTerms, value_append, ih, push, List.map_cons, List.sum_cons]; push_cast; ring
  have some (p : ℕ) (u w : List ℕ) : (deletions T F (some p) u w).value s Λ D =
      mwordGapSum (fun i j => gapValue T K i j y) 0 p
        (fun v => (F (u.reverse ++ v)).value s Λ Y) w := by
    induction w generalizing p u with
    | nil => simp [deletions, mwordGapSum]
    | cons a w ih =>
      simp only [deletions, forceSum_eq, value_append, gap, ih, mwordGapSum, gapValue,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      push_cast; ring
  cases w with
  | nil => simp [deletions, mwordVar]
  | cons a w =>
    simp only [deletions, forceSum_eq, value_append, gap, some, mwordVar, gapValue,
      List.reverse_singleton, List.singleton_append, List.nil_append, List.reverse_nil]
    push_cast; ring

theorem gapValue_mul (h : MwordBehind T b B c c' K G) (hy : y ∈ Ioo b B) {i j : ℕ}
    (hij : i = j ∨ (findGap i j T.gaps).isSome = true) :
    gapValue T K i j y * (c i y - c j y) = c' i y - c' j y := by
  by_cases e : i = j
  · subst e; simp
  have hs := hij.resolve_left e
  rw [gapValue, MwordTable.gap, Bool.eq_false_iff.2 (mt Nat.eq_of_beq_eq_true e), Bool.cond_false]
  have hg := h.gap
  generalize T.gaps = L at hs hg
  induction L with
  | nil => simp [findGap] at hs
  | cons p L ih =>
    rw [findGap] at hs ⊢
    cases hp : (Nat.beq p.1 i && Nat.beq p.2.1 j) || (Nat.beq p.1 j && Nat.beq p.2.1 i) with
    | false =>
      rw [hp] at hs
      exact ih hs fun q hq => hg q (List.mem_cons_of_mem _ hq)
    | true =>
      have h1 := hg p List.mem_cons_self y hy
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hp
      rw [Bool.cond_true, Option.getD_some]
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem gapValue_continuousOn (h : MwordBehind T b B c c' K G) (i j : ℕ) :
    ContinuousOn (gapValue T K i j) (Ioo b B) :=
  continuousOn_list_sum _ fun k _ => continuousOn_const.mul (h.ker k.1)

end MwordBehind

namespace MwordCross

variable {T : MwordTable} {b B B₀ s : ℝ} {c c' K K₀ : ℕ → ℝ → ℝ} {G : List ℕ → ℝ → ℝ} {Λ : ℕ → ℝ}

theorem mwordInf_match (h : MwordCross T b B c c' K G) (hb : b < B) {w : List ℕ}
    (hw : ∀ i ∈ w, i < T.lead.length) : MwordMatch b fun y => mwordInf (w.map (c · y)) := by
  have key (σ : ℝ) (hσ : |σ| = 1) :
      MwordReg (𝓝[>] 0) (fun ε => mwordInf (w.map (c · (b + σ * ε))))
        (mwordInf (w.map (c · b))) := by
    have hb' : b ∈ Ico b B := ⟨le_rfl, hb⟩
    refine mwordInf_reg (e := fun i ε => c i (b + σ * ε)) (fun _ => h.zero _) (h.zero b)
      (fun i hi h0 => h.pos i (Nat.pos_of_ne_zero h0) (hw i hi) b hb') fun i hi h0 => ?_
    obtain ⟨C, hC⟩ := (h.deriv i (Nat.pos_of_ne_zero h0) (hw i hi) b hb').isBigO_sub.bound
    have ht : Tendsto (fun ε => b + σ * ε) (𝓝[>] 0) (𝓝 b) :=
      (Continuous.tendsto' (by fun_prop) 0 b (by simp)).mono_left nhdsWithin_le_nhds
    refine ⟨C, ?_⟩
    filter_upwards [ht.eventually hC, self_mem_nhdsWithin] with ε h1 (h2 : 0 < ε)
    simpa [abs_mul, hσ, abs_of_pos h2] using h1
  exact ⟨_, by simpa using key 1 (by simp), by simpa [← sub_eq_add_neg] using key (-1) (by simp)⟩

/-- **Fibration across the root `b`** for functions `H` of a word with the derivative rule of the
words at infinity, on a class `P` of words that contains the subwords. -/
theorem _root_.QED.Polylog.MwordBehind.fib_eq_of (h : MwordBehind T b B c c' K G)
    (h₀ : MwordFamily T B₀ s c c' K₀ Λ)
    (hB₀ : 0 < B₀) (hT : T.ok = true) (hG : ∀ᶠ y in 𝓝[<] b, Mult (G · y)) {H : List ℕ → ℝ → ℝ}
    {P : List ℕ → Prop} (hP : ∀ w, P w → (∀ i ∈ w, i < T.lead.length) ∧ ∀ u, u.Sublist w → P u)
    (h1 : ∀ y ∈ Ioo b B, H [] y = 1) (hm : ∀ w, P w → MwordMatch b (H w))
    (hd : ∀ w, P w → ∀ y ∈ Ioo b B,
      HasDerivAt (H w) (mwordVar (fun i j => gapValue T K i j y) 0 (H · y) w) y) (n : ℕ)
    (hl : ∀ m ≤ n, ∀ w : List ℕ, w.length ≤ m → P w →
      ∀ᶠ y in 𝓝[<] b, H w y = (fib T m w).value s Λ (G · y)) :
    ∀ w : List ℕ, w.length ≤ n → P w →
      ∀ y ∈ Ioo b B, H w y = (fib T n w).value s Λ (G · y) := by
  have nil (y : ℝ) (hy : y ∈ Ioo b B) : H [] y = one.value s Λ (G · y) := by
    rw [one_value s Λ ⟨h.nil y, (h.mul_eq hG · · y hy)⟩, h1 y hy]
  induction n with
  | zero =>
    intro w hw _ y hy
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)]
    exact nil y hy
  | succ n ih =>
    intro w hw hPw y hy
    cases w with
    | nil => exact nil y hy
    | cons a w =>
      set v := a :: w with hv
      have hT' := hT
      simp only [ok, Bool.and_eq_true] at hT'
      have hscale (i : ℕ) (hiv : i ∈ v) :
          i = 0 ∨ (0 < i ∧ i < T.lead.length) ∧ (T.leadOf i).1 ∈ T.scales := by
        rcases i with - | i
        · exact Or.inl rfl
        · have h2 := (hP v hPw).1 _ hiv
          refine Or.inr ⟨⟨i.succ_pos, h2⟩, ?_⟩
          have h3 : T.leadOf (i + 1) = T.lead.tail[i]'(by simp; omega) := by
            simp [leadOf, List.getElem?_eq_getElem h2]
          simpa using List.all_eq_true.1 hT'.1.1.2 _ (h3 ▸ List.getElem_mem _)
      have hlim {Y : List ℕ → ℝ} (hY : Mult Y) :=
        h₀.limit_reg hB₀ hT hY (of_decide_eq_true hT'.1.2) hscale
      set A := (limit T T.scales v).value s Λ fun w => if w = [] then 1 else 0
      refine MwordMatch.eq_right (B := B) (hm v hPw) (h.value_match _) (hd v hPw)
        (fun y hy => ?_) (hl _ le_rfl v hw hPw) hy
      · have h1 := (h.value_hasDerivAt (s := s) (Λ := Λ) hy
          (deletions T (fib T n) none [] v)).const_add A
        rw [MwordBehind.deletions_value] at h1
        refine (h1.congr_deriv (mwordVar_congr _ 0 fun u hu hlen => (ih
          (fun m hm => hl m (hm.trans n.le_succ)) u (by omega) ((hP v hPw).2 u hu)
          y hy).symm)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
        rw [fib, collect_value, value_append]
        exact congrArg (· + _) ((hlim ⟨h.nil t, (h.mul_eq hG · · t ht)⟩).unique_zero
          (hlim mword_mult_zero))

/-- **Fibration of one word across the root `b`**, for any weight and any position of the root.
The words `G` may already be continued through roots on the left of `b`. -/
theorem fib_eq (h : MwordCross T b B c c' K G) (h₀ : MwordFamily T B₀ s c c' K₀ Λ) (hB₀ : 0 < B₀)
    (hT : T.ok = true) (hG : ∀ᶠ y in 𝓝[<] b, Mult (G · y)) (n : ℕ)
    (hl : ∀ m ≤ n, ∀ w : List ℕ, w.length ≤ m → (∀ i ∈ w, i < T.lead.length) →
      okWord T (w ++ [0]) = true → ∀ᶠ y in 𝓝[<] b,
        mwordInf (w.map (c · y)) = (fib T m w).value s Λ (G · y)) :
    ∀ w : List ℕ, w.length ≤ n → (∀ i ∈ w, i < T.lead.length) → okWord T (w ++ [0]) = true →
      ∀ y ∈ Ioo b B, mwordInf (w.map (c · y)) = (fib T n w).value s Λ (G · y) := by
  intro w hw hi hok y hy
  refine h.fib_eq_of h₀ hB₀ hT hG (H := fun w y => mwordInf (w.map (c · y)))
    (P := fun w => (∀ i ∈ w, i < T.lead.length) ∧ okWord T (w ++ [0]) = true)
    (fun w hw => ⟨hw.1, fun u hu => ⟨fun i hi => hw.1 i (hu.subset hi),
      okWord_iff.2 ((okWord_iff.1 hw.2).sublist (hu.append_right [0]))⟩⟩) (fun y _ => by simp)
    (fun w hw => h.mwordInf_match (hy.1.trans hy.2) hw.1) (fun w hw y hy => ?_) n
    (fun m hm w h1 h2 => hl m hm w h1 h2.1 h2.2) w hw ⟨hi, hok⟩ y hy
  · have hd (i : ℕ) (hiv : i ∈ 0 :: w) (y : ℝ) (hy : y ∈ Ioo b B) :
        HasDerivAt (c i) (c' i y) y := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [h.zero', show c 0 = fun _ => 0 from funext h.zero]
        exact hasDerivAt_const y 0
      · exact h.deriv i h0 (hw.1 i ((List.mem_cons.1 hiv).resolve_left h0.ne')) y ⟨hy.1.le, hy.2⟩
    refine mwordInf_hasDerivAt (g := gapValue T K) isOpen_Ioo (fun y _ => h.zero y)
      (fun i hiv h0 y hy => h.pos i (Nat.pos_of_ne_zero h0) (hw.1 i hiv) y ⟨hy.1.le, hy.2⟩)
      hd (fun i hiv => ?_) (fun i _ j _ => h.gapValue_continuousOn i j) gapValue_symm
      (gapValue_self 0) (fun y hy => ((okWord_iff.1 hw.2).imp fun hij =>
        h.gapValue_mul hy hij).isChain) hy
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [show c' 0 = fun _ => 0 from funext h.zero']
      exact continuousOn_const
    · exact h.cont i h0 (hw.1 i ((List.mem_cons.1 hiv).resolve_left h0.ne'))

end MwordCross

/-- The words `mwordGlue b mword` satisfy the hypotheses. On the left is the known expansion. -/
theorem mwordBehind_glue {T : MwordTable} {b B s : ℝ} {c c' : ℕ → ℝ → ℝ} {R Λ : ℕ → ℝ} (hb : 0 < b)
    (hR0 : R 0 = 0) (hR : ∀ k, 0 < k → 0 < R k ∨ R k = -b) (hT : T.ok = true)
    (h₀ : MwordFamily T b s c c' (fun k y => (y + R k)⁻¹) Λ)
    (hg : ∀ p ∈ T.gaps, ∀ y ∈ Ioo b B, (p.2.2.map fun k => (k.2 : ℝ) * (y + R k.1)⁻¹).sum *
      (c p.1 y - c p.2.1 y) = c' p.1 y - c' p.2.1 y) :
    let G : List ℕ → ℝ → ℝ := fun w => mwordGlue b mword (w.map R)
    MwordBehind T b B c c' (fun k y => (y + R k)⁻¹) G ∧ ∀ y ∈ Ioo 0 b, Mult (G · y) ∧
      ∀ n, ∀ w : List ℕ, w.length ≤ n → (∀ i ∈ w, i < T.lead.length) →
        okWord T (w ++ [0]) = true → mwordInf (w.map (c · y)) = (fib T n w).value s Λ (G · y) := by
  intro G
  have hP (w : List ℕ) : ∀ r ∈ w.map R, (0 ≤ r ∨ r ≤ -b) ∧ 0 ≤ r + b := fun r hr => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    rcases k.eq_zero_or_pos with rfl | h
    · simp [hR0, hb.le]
    · rcases hR k h with h | h
      · exact ⟨Or.inl h.le, by linarith⟩
      · simp [h]
  have hK (w : List ℕ) (y : ℝ) : mwordK (fun k y => (y + R k)⁻¹) 0 w y = mword (w.map R) y := by
    refine mwordK_eq_mword (fun k _ => ⟨fun h => h ▸ hR0, fun h => ?_⟩) (fun _ _ _ => rfl) y
    by_contra h0
    rcases hR k (Nat.pos_of_ne_zero h0) with h1 | h1 <;> linarith
  have h : MwordBehind T b B c c' (fun k y => (y + R k)⁻¹) G :=
    { gap := hg
      nil := (mwordCont_mword.glue hb).nil
      ker := fun k => ContinuousOn.inv₀ (by fun_prop) fun y hy => by
        have := (hP [k] (R k) (by simp)).2
        linarith [hy.1]
      word := fun k w y hy => (mwordCont_mword.glue hb).deriv _ _ (hP (k :: w)) y
        (hb.trans hy.1) (by simpa using hy.1.ne')
      glue := fun w => mwordCont_mword.glue_match hb (hP w) }
  have hG {y : ℝ} (hy : y ∈ Ioo 0 b) : (G · y) = fun w => mwordK (fun k y => (y + R k)⁻¹) 0 w y :=
    funext fun w => by rw [hK]; exact ite_eq_left hy.2
  exact ⟨h, fun y hy => ⟨by rw [hG hy]; exact mwordK_mult h₀.good hy, fun m w h1 h2 h3 => by
    rw [hG hy]; exact h₀.fib_eq hb hT m w h1 h2 h3 y hy⟩⟩

/-- **Fibration of the words at infinity behind one simple root.** -/
theorem mwordCross_glue {T : MwordTable} {b B s : ℝ} {c c' : ℕ → ℝ → ℝ} {R Λ : ℕ → ℝ} (hb : 0 < b)
    (hR0 : R 0 = 0) (hR : ∀ k, 0 < k → 0 < R k ∨ R k = -b) (hT : T.ok = true)
    (h₀ : MwordFamily T b s c c' (fun k y => (y + R k)⁻¹) Λ)
    (hpos : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ico b B, 0 < c i y)
    (hd : ∀ i, 0 < i → i < T.lead.length → ∀ y ∈ Ico b B, HasDerivAt (c i) (c' i y) y)
    (hc : ∀ i, 0 < i → i < T.lead.length → ContinuousOn (c' i) (Ioo b B))
    (hg : ∀ p ∈ T.gaps, ∀ y ∈ Ioo b B, (p.2.2.map fun k => (k.2 : ℝ) * (y + R k.1)⁻¹).sum *
      (c p.1 y - c p.2.1 y) = c' p.1 y - c' p.2.1 y) :
    let G : List ℕ → ℝ → ℝ := fun w => mwordGlue b mword (w.map R)
    ∀ y ∈ Ioo b B, Mult (G · y) ∧ ∀ w : List ℕ, (∀ i ∈ w, i < T.lead.length) →
      okWord T (w ++ [0]) = true →
        mwordInf (w.map (c · y)) = (fib T w.length w).value s Λ (G · y) := by
  intro G y hy
  obtain ⟨h, h1⟩ := mwordBehind_glue hb hR0 hR hT h₀ hg
  have hl : ∀ᶠ y in 𝓝[<] b, y ∈ Ioo 0 b := Ioo_mem_nhdsLT hb
  have hm : ∀ᶠ y in 𝓝[<] b, Mult (G · y) := hl.mono fun y hy => (h1 y hy).1
  exact ⟨⟨h.nil y, (h.mul_eq hm · · y hy)⟩, fun w hw hok =>
    MwordCross.fib_eq { h with
      zero := h₀.zero, zero' := h₀.zero', pos := hpos, deriv := hd, cont := hc } h₀ hb hT hm _
      (fun m _ w h2 h3 h4 => hl.mono fun y hy => (h1 y hy).2 m w h2 h3 h4) w le_rfl hw hok y hy⟩

end QED.Polylog
