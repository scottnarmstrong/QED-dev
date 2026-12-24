/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.PVWordLeft
public import QED.Polylog.MovingWordSmall
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Words with one vanishing letter

`PVPrim a f κ v`: the function `f` on `(0, ∞)` has a primitive outside the point `a`, equal to
`κ log |u - a|` plus a function with a limit at `a`, with regularised values `0` at `0` and `v`
at `∞`. The logarithm is even in `u - a`, so `v` is the principal value of `∫ f`. The number `κ`
is the residue at `a`.

The main theorem `pvPrim_word` treats `mword w u / (u - a)` for a word `w` with positive letters.
Its value `pvWord a w` contains only words with positive letters. On `u < a` the substitution of
`PVWordLeft` is used and on `u > a` the shift `u = a + r`. There is no condition on `a > 0`, and
derivatives in parameters follow from `mwordInf_hasDerivAt` for positive letters.
-/

@[expose] public section

open Set Filter Polynomial Real
open scoped Topology

namespace QED.Polylog

/-- `f` has a primitive through the pole `a` with residue `κ`, with regularised values `0`
at `0` and `v` at `∞`. -/
def PVPrim (a : ℝ) (f : ℝ → ℝ) (κ v : ℝ) : Prop :=
  ∃ (G : ℝ → ℝ) (ℓ : ℝ), (∀ u > 0, u ≠ a → HasDerivAt G (f u) u) ∧
    MwordReg (𝓝[>] 0) G 0 ∧ MwordReg atTop G v ∧
    Tendsto (fun u => G u - κ * log |u - a|) (𝓝[≠] a) (𝓝 ℓ)

/-- The principal value of `∫ mword w u / (u - a)` over `(0, ∞)`, in positive letters. -/
noncomputable def pvWord (a : ℝ) (w : List ℝ) : ℝ :=
  mwordConv (fun x => mwordInf (0 :: x.map (· + a))) (fun y => mword y a) w -
    mwordComb (mwordMoeb a w) (fun v => mwordInf (1 :: v)) - mword w a * log a

variable {a : ℝ} {w : List ℝ}

/-! ### Auxiliary expansions -/

/-- A function differentiable at `0` has its value as regularised limit. -/
theorem mwordReg_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' 0) :
    MwordReg (𝓝[>] 0) f (f 0) := by
  obtain ⟨C, hC⟩ := h.isBigO_sub.bound
  refine mwordReg_of_le_zero (g := fun _ => f 0) (A := C) one_pos ?_ (mwordReg_const _ _)
  filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with y hy hy0
  rw [rpow_one]
  simpa [abs_of_pos (mem_Ioi.1 hy0)] using hy

theorem MwordReg.poly {l : Filter ℝ} {g : ℝ → ℝ} (h : MwordReg l g 0) (P : ℝ[X]) :
    MwordReg l (fun x => P.eval (g x)) (P.coeff 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa only [eval_add, coeff_add] using hP.add hQ
  | monomial n q =>
    have := (h.pow n).const_mul q
    rcases n with - | n
    · simpa using this
    · simpa [coeff_monomial] using this

theorem log_sub_reg (a : ℝ) : MwordReg atTop (fun x => log (x - a)) 0 := by
  have h : MwordReg atTop (fun x => log (x - a) - log x) 0 := by
    refine ⟨0, coeff_zero 0, fun n => ?_⟩
    simp only [eval_zero, sub_zero]
    refine mword_remainder_atTop (A := 2 * |a|) (δ := 1) one_pos ?_ n
    filter_upwards [eventually_ge_atTop (2 * |a| + 1)] with x hx
    have h0 := abs_nonneg a
    have hx0 : 0 < x := by linarith
    have h1 : x / 2 ≤ x - a := by linarith [le_abs_self a]
    have h2 : 0 < x - a := by linarith
    rw [rpow_neg_one, ← log_div h2.ne' hx0.ne', abs_le]
    have h3 := one_sub_inv_le_log_of_pos (div_pos h2 hx0)
    have h4 := log_le_sub_one_of_pos (div_pos h2 hx0)
    constructor
    · refine le_trans ?_ h3
      have h5 : (1 : ℝ) - ((x - a) / x)⁻¹ = -(a / (x - a)) := by field_simp; ring
      rw [h5, neg_le_neg_iff]
      calc a / (x - a) ≤ |a| / (x - a) := by gcongr; exact le_abs_self a
        _ ≤ |a| / (x / 2) := by gcongr
        _ = 2 * |a| * x⁻¹ := by field_simp
    · refine h4.trans ?_
      have h5 : (x - a) / x - 1 = -a * x⁻¹ := by field_simp; ring
      rw [h5]
      exact mul_le_mul_of_nonneg_right (by linarith [neg_le_abs a]) (inv_pos.2 hx0).le
  simpa using h.add (mwordReg_log atTop)

/-- Regularised values at infinity do not change under a shift. -/
theorem MwordReg.comp_sub {f : ℝ → ℝ} {c : ℝ} (h : MwordReg atTop f c) (a : ℝ) :
    MwordReg atTop (fun x => f (x - a)) c := by
  obtain ⟨P, rfl, h⟩ := h
  have hsub : Tendsto (fun x : ℝ => x - a) atTop atTop := tendsto_atTop_add_const_right _ _
    tendsto_id
  have h1 : MwordReg atTop (fun x => f (x - a) - P.eval (log (x - a))) 0 := by
    refine ⟨0, coeff_zero 0, fun n => ?_⟩
    simp only [eval_zero, sub_zero]
    have h2 := ((h n).comp hsub).norm.const_mul (2 ^ n)
    rw [norm_zero, mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop (2 * |a| + 2 * a + 4)] with x hx
    have h0 := neg_abs_le a
    have h3 := le_abs_self a
    have hx1 : 1 ≤ x := by linarith
    have hx2 : 2 ≤ x - a := by linarith
    have h4 : log x ≤ 2 * log (x - a) := by
      rw [← Real.log_rpow (by linarith), rpow_two]
      exact log_le_log (by linarith) (by nlinarith)
    simp only [Function.comp_apply, norm_mul, norm_pow, Real.norm_eq_abs]
    rw [mul_left_comm, ← mul_pow]
    gcongr
    rwa [abs_of_nonneg (log_nonneg hx1), abs_of_nonneg (log_nonneg (by linarith))]
  simpa using h1.add ((log_sub_reg a).poly P)

/-! ### The right side -/

/-- A word with a nonzero letter vanishes at the base point. -/
theorem mword_tendsto_zero (hw : ∀ r ∈ w, 0 ≤ r) (hz : ¬MwordZeros 0 w) :
    Tendsto (mword w) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨μ, Λ, h0, h1, -, h⟩ := mwordIn_exists hw
  obtain ⟨C, hC, hb⟩ := mwordK_bound (α := ℝ) w.length (ε := 1 / 4) (κ := 1)
    (by norm_num) le_rfl le_rfl
  have ht := (HPL.tendsto_rpow_nhdsGT_zero (r := 1 / 4) (by norm_num)).const_mul
    (C * μ ^ (-(2 * (1 / 4) : ℝ)))
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hb mwordKernel 0 w rfl μ x h0 h1 hx (h.bound h0 x)).2.1 hz

/-- **Shift of a word.** -/
theorem mword_add (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r) {x : ℝ} (hx : 0 < x) :
    mword w (x + a) =
      mwordConv (fun u => mword (u.map (· + a)) x) (fun y => mword y a) w := by
  induction w generalizing x with
  | nil => simp [mwordConv, mword]
  | cons c w ih =>
    have hc := hw c List.mem_cons_self
    have hw' : ∀ r ∈ w, 0 ≤ r := fun r hr => hw r (List.mem_cons_of_mem _ hr)
    have hs (u v : List ℝ) (h : u ++ v = w) : ∀ r ∈ (c :: u).map (· + a), 0 ≤ r := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
      have : 0 ≤ s := by
        rcases List.mem_cons.1 hs with rfl | hs
        · exact hc
        · exact hw' s (h ▸ List.mem_append_left _ hs)
      positivity
    refine mword_eq_of_deriv (B := x + 1) (c := mword (c :: w) a)
      (f := fun y => mword (c :: w) (y + a))
      (g := fun y => mwordConv (fun u => mword (u.map (· + a)) y) (fun y => mword y a) (c :: w))
      (d := fun y => (y + (c + a))⁻¹ * mword w (y + a))
      (fun y hy => ?_) (fun y hy => ?_) ?_ ?_ ⟨hx, by linarith⟩
    · have h := (mword_hasDerivAt hw (add_pos hy.1 ha)).comp_add_const y a
      rwa [show y + a + c = y + (c + a) by ring] at h
    · rw [ih hw' hy.1, ← mwordConv_mul]
      simp only [mwordConv]
      have h := mwordConv_hasDerivAt (F := fun y u => mword ((c :: u).map (· + a)) y)
        (F' := fun u => (y + (c + a))⁻¹ * mword (u.map (· + a)) y) (g := fun y => mword y a)
        (w := w) (x := y) fun u v h => mword_hasDerivAt (hs u v h) hy.1
      refine (h.const_add (mword (c :: w) a)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      simp [mword]
    · have h := mword_hasDerivAt hw (x := 0 + a) (by linarith)
      simpa using mwordReg_of_hasDerivAt (h.comp_add_const 0 a)
    · have h := mwordConv_reg (l := 𝓝[>] 0) (w := c :: w)
        (F := fun y u => mword (u.map (· + a)) y) (G := fun _ v => mword v a)
        (A := fun u => if u = [] then 1 else 0) (B := fun v => mword v a) fun u v huv => ?_
      · have e : mwordConv (fun u : List ℝ => if u = [] then (1 : ℝ) else 0)
            (fun v => mword v a) (c :: w) = mword (c :: w) a := by
          have h0 (w : List ℝ) : mwordConv (fun _ : List ℝ => (0 : ℝ)) (fun v => mword v a) w
              = 0 := by simpa using mwordConv_mul 0 (fun _ : List ℝ => (0 : ℝ)) _ w
          simp [mwordConv, h0]
        rwa [e] at h
      · have hu : ∀ r ∈ u.map (· + a), 0 ≤ r := by
          intro r hr
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
          have := hw s (huv ▸ List.mem_append_left _ hs)
          positivity
        have h := (mword_reg_zero hu).mul (mwordReg_const (𝓝[>] 0) (mword v a))
        simpa using h

/-- Primitive on the right of the pole. -/
noncomputable def pvRight (a : ℝ) (w : List ℝ) (u : ℝ) : ℝ :=
  mwordConv (fun x => mword (0 :: x.map (· + a)) (u - a)) (fun y => mword y a) w

theorem pvRight_letters (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r) {u v : List ℝ} (h : u ++ v = w) :
    ∀ r ∈ 0 :: u.map (· + a), 0 ≤ r := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact le_rfl
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    have := hw s (h ▸ List.mem_append_left _ hs)
    positivity

theorem pvRight_hasDerivAt (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r) {u : ℝ} (hu : a < u) :
    HasDerivAt (pvRight a w) ((u - a)⁻¹ * mword w u) u := by
  have hx : 0 < u - a := sub_pos.2 hu
  have e := mword_add ha hw hx
  rw [sub_add_cancel] at e
  rw [e, ← mwordConv_mul]
  refine mwordConv_hasDerivAt fun x y h => ?_
  simpa using (mword_hasDerivAt (pvRight_letters ha hw h) hx).comp_sub_const u a

theorem pvRight_reg (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r) : MwordReg atTop (pvRight a w)
    (mwordConv (fun x => mwordInf (0 :: x.map (· + a))) (fun y => mword y a) w) :=
  mwordConv_reg (F := fun u x => mword (0 :: x.map (· + a)) (u - a))
    (G := fun _ y => mword y a) fun _ _ h =>
      ((mword_reg_atTop (pvRight_letters ha hw h)).comp_sub a).mul (mwordReg_const _ _)

theorem pvRight_tendsto (ha : 0 < a) (hw : ∀ r ∈ w, 0 ≤ r) :
    Tendsto (fun u => pvRight a w u - mword w a * log |u - a|) (𝓝[>] a) (𝓝 0) := by
  have hs : Tendsto (fun u => u - a) (𝓝[>] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_id.sub continuous_const).tendsto' a 0 (sub_self a)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 hu
  have h0 (u : ℝ) : mword [0] u = log u := by
    simp [mword, mwordK_of_zeros (show MwordZeros (0 : ℝ) [0] by simp [MwordZeros])]
  cases w with
  | nil => simp [pvRight, mwordConv, h0, log_abs, show mword [] a = 1 by simp [mword]]
  | cons c w =>
    have h : Tendsto (fun u => mwordConv (fun x => mword (0 :: (c :: x).map (· + a)) (u - a))
        (fun y => mword y a) w) (𝓝[>] a) (𝓝 0) := by
      refine mwordConv_rec (P := fun F => Tendsto F (𝓝[>] a) (𝓝 0))
        (F := fun u x => mword (0 :: (c :: x).map (· + a)) (u - a))
        (G := fun _ y => mword y a) (fun F G hF hG => by simpa using hF.add hG) fun x y h => ?_
      have hl := pvRight_letters (u := c :: x) (v := y) ha hw (by rw [← h, List.cons_append])
      have h1 := (mword_tendsto_zero hl fun hz => ?_).comp hs
      · simpa using h1.mul_const (mword y a)
      · have h2 := hz (c + a) (by simp)
        linarith [hw c List.mem_cons_self]
    refine h.congr fun u => ?_
    simp only [pvRight, mwordConv, List.map_nil, h0, log_abs]
    ring

/-! ### The left side -/

/-- The polynomial in `log r` that a combination of words approaches at infinity. -/
noncomputable def mwordCombAsym (L : List (ℤ × List ℝ)) (f : List ℝ → List ℝ) : ℝ[X] :=
  (L.map fun p => C (p.1 : ℝ) * mwordAsym (f p.2)).sum

theorem mwordCombAsym_coeff (L : List (ℤ × List ℝ)) (f : List ℝ → List ℝ) (n : ℕ) :
    (mwordCombAsym L f).coeff n = mwordComb L fun v => (mwordAsym (f v)).coeff n := by
  induction L with
  | nil => simp [mwordCombAsym, mwordComb]
  | cons p L ih =>
    simp only [mwordCombAsym, mwordComb, List.map_cons, List.sum_cons, coeff_add,
      coeff_C_mul] at ih ⊢
    rw [ih]

theorem mwordComb_tendsto {L : List (ℤ × List ℝ)} {f : List ℝ → List ℝ}
    (h : ∀ p ∈ L, ∀ r ∈ f p.2, 0 ≤ r) :
    Tendsto (fun x => mwordComb L (fun v => mword (f v) x) -
      (mwordCombAsym L f).eval (log x)) atTop (𝓝 0) := by
  induction L with
  | nil => simp [mwordComb, mwordCombAsym]
  | cons p L ih =>
    have h1 := (mword_expansion_atTop (h p List.mem_cons_self) 0).const_mul (p.1 : ℝ)
    have h2 := h1.add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [mul_zero, add_zero, pow_zero, mul_one] at h2
    refine h2.congr fun x => ?_
    simp only [mwordComb, mwordCombAsym, List.map_cons, List.sum_cons, eval_add, eval_mul,
      eval_C]
    ring

/-- The word with the vanishing letter in front, on the left of the pole. -/
theorem mword_neg_moeb (ha : 0 < a) (hw : ∀ r ∈ w, 0 < r) {x : ℝ} (hx : 0 < x) :
    mword (-a :: w) (a * x / (1 + x)) =
      -mwordComb (mwordMoeb a w) fun v => mword (1 :: v) x := by
  have hg : ∀ r ∈ -a :: w, 0 < r ∨ r ≤ -a := fun r hr =>
    (List.mem_cons.1 hr).elim (fun h => Or.inr h.le) fun h => Or.inl (hw r h)
  have hn := mwordMoeb_nonneg ha hw
  refine mword_eq_of_deriv (B := x + 1) (c := 0)
    (f := fun y => mword (-a :: w) (a * y / (1 + y)))
    (g := fun y => -mwordComb (mwordMoeb a w) fun v => mword (1 :: v) y)
    (d := fun y => -((y + 1)⁻¹ * mwordComb (mwordMoeb a w) fun v => mword v y))
    (fun y hy => ?_) (fun y hy => (mwordComb_hasDerivAt zero_le_one hy.1 hn).neg)
    (mwordK_comp_reg_zero ha hg (List.cons_ne_nil _ _) (moeb_pos ha) (moeb_le ha)) ?_
    ⟨hx, by linarith⟩
  · have hy0 := hy.1
    refine ((mwordK_hasDerivAt (B := a) (fun c hc => mwordGood_real ((hg c hc).imp_left le_of_lt))
      ⟨moeb_pos ha y hy0, moeb_lt ha y hy0⟩).comp y (moeb_hasDerivAt hy0)).congr_deriv ?_
    rw [← mword_moeb ha hw hy0, mwordKernel]
    have h1 : 1 + y ≠ 0 := by linarith
    have h2 : (a * y / (1 + y) + -a)⁻¹ = -((1 + y) / a) := by
      rw [div_add' _ _ _ h1, inv_div, show a * y + -a * (1 + y) = -a by ring, div_neg]
    rw [h2, add_comm y 1]
    change -((1 + y) / a) * mword w _ * _ = _
    field_simp
  · have h := mwordComb_reg (l := 𝓝[>] 0) (F := fun v => mword (1 :: v)) (A := fun _ => 0)
      (L := mwordMoeb a w) fun p hp => by
        simpa using mword_reg_zero (w := 1 :: p.2) (by simpa using hn p hp)
    simpa [mwordComb] using h.const_mul (-1)

/-- The constant on the left of the pole. -/
theorem pvLeft_tendsto (ha : 0 < a) (hw : ∀ r ∈ w, 0 < r) :
    Tendsto (fun u => mword (-a :: w) u - mword w a * log |u - a|) (𝓝[<] a)
      (𝓝 (-mwordComb (mwordMoeb a w) (fun v => mwordInf (1 :: v)) - mword w a * log a)) := by
  have hn := mwordMoeb_nonneg ha hw
  set L := mwordMoeb a w with hL
  set h := mword w a with hh
  -- the words without the pole converge, so their polynomial is constant
  have hR : mwordCombAsym L id = C h := by
    have h1 := mwordComb_tendsto (L := L) (f := id) hn
    have h2 : Tendsto (fun x => mwordComb L fun v => mword v x) atTop (𝓝 h) := by
      have hc : ContinuousAt (mword w) a :=
        (mword_continuousOn fun r hr => (hw r hr).le).continuousAt (Ioi_mem_nhds ha)
      refine (hc.tendsto.comp (moeb_tendsto a)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact mword_moeb ha hw hx
    have h3 := h2.sub h1
    simp only [id, sub_sub_cancel, sub_zero] at h3
    have h4 : Tendsto (fun x => (mwordCombAsym L id).eval x) atTop (𝓝 h) := by
      refine (h3.comp tendsto_exp_atTop).congr fun x => ?_
      simp
    obtain ⟨h5, h6⟩ := (Polynomial.tendsto_nhds_iff _).1 h4
    rw [eq_C_of_degree_le_zero h6, ← h5, leadingCoeff, natDegree_eq_zero_iff_degree_le_zero.2 h6]
  have hQ : mwordCombAsym L (fun v => 1 :: v) =
      C (mwordComb L fun v => mwordInf (1 :: v)) + C h * X := by
    ext n
    rw [mwordCombAsym_coeff]
    rcases n with - | n
    · simp [mwordInf]
    · have h1 : (mwordComb L fun v => (mwordAsym (1 :: v)).coeff (n + 1)) =
          (mwordCombAsym L id).coeff n / (n + 1) := by
        rw [mwordCombAsym_coeff]
        simp only [mwordAsym_coeff_succ, id]
        clear hR hn
        induction L with
        | nil => simp [mwordComb]
        | cons p L ih =>
          simp only [mwordComb, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]; ring
      rw [h1, hR]
      rcases n with - | n
      · simp
      · simp
  have h1 := mwordComb_tendsto (L := L) (f := fun v => 1 :: v) fun p hp => by
    simpa using hn p hp
  simp only [hQ, eval_add, eval_C, eval_mul, eval_X] at h1
  have h2 : Tendsto (fun x : ℝ => log (1 + x) - log x) atTop (𝓝 0) := by
    have h3 : Tendsto (fun x : ℝ => log (1 + x⁻¹)) atTop (𝓝 (log (1 + 0))) :=
      (tendsto_const_nhds.add tendsto_inv_atTop_zero).log (by norm_num)
    rw [add_zero, log_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← log_div (by linarith) hx.ne', add_div, div_self hx.ne', one_div, add_comm]
  have h3 := (h1.neg.add (h2.const_mul h)).add_const
    (-mwordComb L (fun v => mwordInf (1 :: v)) - h * log a)
  simp only [neg_zero, mul_zero, zero_add] at h3
  -- return to `u`
  have hr : Tendsto (fun u => u / (a - u)) (𝓝[<] a) atTop := by
    refine Tendsto.pos_mul_atTop ha (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · exact (Continuous.tendsto' (by fun_prop) a 0 (sub_self a)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using sub_pos.2 hu
  refine (h3.comp hr).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha] with u hu
  have h4 : 0 < a - u := sub_pos.2 hu.2
  have h5 : 0 < u / (a - u) := div_pos hu.1 h4
  have h6 : 1 + u / (a - u) = a / (a - u) := by field_simp; ring
  have h7 : a * (u / (a - u)) / (1 + u / (a - u)) = u := by
    rw [h6]; field_simp
  have h8 := mword_neg_moeb ha hw h5
  rw [h7] at h8
  simp only [Function.comp_apply]
  rw [h8, h6, log_div ha.ne' h4.ne', abs_sub_comm, abs_of_pos h4]
  ring

/-! ### The main theorem -/

/-- **A word divided by `u - a`.** No condition relates `a` to the letters. -/
theorem pvPrim_word (ha : 0 < a) (hw : ∀ r ∈ w, 0 < r) :
    PVPrim a (fun u => (u - a)⁻¹ * mword w u) (mword w a) (pvWord a w) := by
  have hw0 : ∀ r ∈ w, 0 ≤ r := fun r hr => (hw r hr).le
  set k := -mwordComb (mwordMoeb a w) (fun v => mwordInf (1 :: v)) - mword w a * log a with hk
  have hg : ∀ r ∈ -a :: w, MwordGood mwordKernel 0 a r := fun r hr =>
    mwordGood_real ((List.mem_cons.1 hr).elim (fun h => Or.inr h.le) fun h => Or.inl (hw0 r h))
  refine ⟨fun u => if u < a then mword (-a :: w) u else k + pvRight a w u, k,
    fun u hu hne => ?_, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · refine ((mwordK_hasDerivAt (B := a) hg ⟨hu, h⟩).congr_of_eventuallyEq ?_)
      filter_upwards [Iio_mem_nhds h] with x hx using ite_eq_left hx
    · refine ((pvRight_hasDerivAt ha hw0 h).const_add k).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with x hx using ite_eq_right (not_lt.2 (le_of_lt hx))
  · refine ((mwordK_reg_zero ha hg).congr ?_)
    filter_upwards [Ioo_mem_nhdsGT ha] with x hx using (ite_eq_left hx.2).symm
  · have h := (mwordReg_const atTop k).add (pvRight_reg ha hw0)
    rw [show k + mwordConv (fun x => mwordInf (0 :: x.map (· + a))) (fun y => mword y a) w =
      pvWord a w by rw [pvWord, hk]; ring] at h
    refine h.congr ?_
    filter_upwards [eventually_ge_atTop a] with x hx using (ite_eq_right (not_lt.2 hx)).symm
  · rw [← Iio_union_Ioi, nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · refine (pvLeft_tendsto ha hw).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [ite_eq_left (mem_Iio.1 hx)]
    · have h := (pvRight_tendsto ha hw0).const_add k
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [ite_eq_right (not_lt.2 (le_of_lt (mem_Ioi.1 hx)))]
      ring

end QED.Polylog
