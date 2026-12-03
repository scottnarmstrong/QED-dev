/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI6MovingHPLShuffle
public import Mathlib.Analysis.Polynomial.Basic
import QED.Polylog.ParamHPL
import QED.Polylog.ExtraIntegrals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Constant term of a moving-letter word at one

Shuffle separates the leading endpoint letters into powers of a single
logarithm. The coefficient words have regular endpoint values, with
remainders small enough to multiply by those powers.
-/

@[expose] public section

open Real Set Filter Topology QED.Polylog.HPL QED.Polylog.ParamHPL

namespace QED.ThreeLoopE

open I6MovingLetter (one)

/-- Coefficient, endpoint-logarithm power and regular word. -/
abbrev I6MovingRegularTerm := ℚ × ℕ × List I6MovingLetter

theorem i6_movingHPL_one_log {s x : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) : i6MovingHPL s [one] x = log (1 - x) := by
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => log (1 - t)) (one.kernel s t) t := by
    refine (((hasDerivAt_id' t).const_sub 1).log (sub_pos.mpr ht.2).ne').congr_deriv ?_
    unfold I6MovingLetter.kernel I6MovingLetter.location
    rw [← neg_sub t 1, div_neg]
    ring
  have hl : Tendsto (fun t : ℝ => log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => log (1 - t)) 0 := by
      exact ((continuousAt_const.sub continuousAt_id).log (by simp))
    simpa only [sub_zero, log_one] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact eqOn_of_hasDerivAt_of_tendsto_left zero_lt_one
    (fun t ht => by simpa only [i6MovingHPL, mul_one] using
      i6_movingHPL_hasDerivAt_argument hs ht one []) hd
    (i6_movingHPL_tendsto_argument_zero hs [one] (by simp [I6MovingLetter.fixed])) hl hx

/-- The insertions of the letter `1` into a word after its first letter (none for `[]`). -/
def i6MovingInsertOne : List I6MovingLetter → List (List I6MovingLetter)
  | [] => []
  | b :: v => (shuffle [one] v).map (b :: ·)

/-- The expansion of `H(1ᵏ · v)` as a list of triples `(c, j, u)` standing for
`c · H(1)ʲ · H(u)`. -/
def i6MovingRegExpand : ℕ → List I6MovingLetter → List I6MovingRegularTerm
  | 0, v => [(1, 0, v)]
  | k + 1, v =>
    (i6MovingRegExpand k v).map
      (fun t : I6MovingRegularTerm => (t.1 / ((k : ℚ) + 1), t.2.1 + 1, t.2.2))
      ++ ((i6MovingInsertOne v).flatMap (i6MovingRegExpand k)).map
        (fun t : I6MovingRegularTerm => (-t.1 / ((k : ℚ) + 1), t.2.1, t.2.2))

/-- The value of an expansion with `H(1)` replaced by `h` and `H(u)` by `F u`. -/
noncomputable def i6MovingEvalExp (h : ℝ) (F : List I6MovingLetter → ℝ)
    (L : List I6MovingRegularTerm) : ℝ :=
  (L.map fun t => (t.1 : ℝ) * h ^ t.2.1 * F t.2.2).sum

theorem i6MovingEvalExp_append (h : ℝ) (F : List I6MovingLetter → ℝ)
    (L M : List I6MovingRegularTerm) :
    i6MovingEvalExp h F (L ++ M) = i6MovingEvalExp h F L + i6MovingEvalExp h F M := by
  simp [i6MovingEvalExp]

/-- The shuffle of `1` with `1ᵏ · v`. -/
theorem i6_moving_sum_shuffle_one_replicate (f : List I6MovingLetter → ℝ)
    (k : ℕ) (v : List I6MovingLetter) :
    ((shuffle [one] (List.replicate k one ++ v)).map f).sum =
      (k + 1) * f (List.replicate (k + 1) one ++ v) +
        ((i6MovingInsertOne v).map fun u => f (List.replicate k one ++ u)).sum := by
  induction k generalizing f with
  | zero =>
    cases v with
    | nil => simp [i6MovingInsertOne]
    | cons b v =>
      simp only [List.replicate_zero, List.nil_append, shuffle_cons_cons, shuffle_nil_left,
        List.map_cons, List.map_nil, List.map_append, List.sum_append, List.sum_cons,
        List.sum_nil, i6MovingInsertOne, List.map_map]
      simp only [List.replicate_succ, List.replicate_zero, List.singleton_append, Nat.cast_zero]
      ring
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, shuffle_cons_cons, shuffle_nil_left,
      List.map_append, List.sum_append, List.map_map, List.map_map, ih (f ∘ (one :: ·))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def,
      List.replicate_succ, List.cons_append]
    push_cast
    ring

/-- The words of `i6MovingInsertOne v` start with the first letter of `v`. -/
theorem head_of_mem_i6MovingInsertOne {v u : List I6MovingLetter} (hu : u ∈ i6MovingInsertOne v) :
    u.head? = v.head? := by
  cases v with
  | nil => simp [i6MovingInsertOne] at hu
  | cons b v =>
    simp only [i6MovingInsertOne, List.mem_map] at hu
    obtain ⟨u', -, rfl⟩ := hu
    rfl

/-- The coefficient words of `i6MovingRegExpand k v` do not start with `1` when `v` does not. -/
theorem head_ne_one_of_mem_i6MovingRegExpand {k : ℕ} {v : List I6MovingLetter}
    (hv : v.head? ≠ some one)
    {t : I6MovingRegularTerm} (ht : t ∈ i6MovingRegExpand k v) : t.2.2.head? ≠ some one := by
  induction k generalizing v t with
  | zero =>
    simp only [i6MovingRegExpand, List.mem_singleton] at ht
    subst ht
    exact hv
  | succ k ih =>
    simp only [i6MovingRegExpand, List.mem_append, List.mem_map, List.mem_flatMap] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, ⟨u, hu, hs⟩, rfl⟩
    · exact ih (t := s) hv hs
    · exact ih (t := s) (by rwa [head_of_mem_i6MovingInsertOne hu]) hs

/-- **Shuffle regularization.** For `v` not starting with `1` (or any `v`) and `0 < x < 1`,
`H(1ᵏ · v; x) = ∑_{(c, j, u)} c · H(1; x)ʲ · H(u; x)` over `i6MovingRegExpand k v`. -/
theorem i6_moving_replicate_one_append_eq {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (k : ℕ) (v : List I6MovingLetter) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    i6MovingHPL s (List.replicate k one ++ v) x =
      i6MovingEvalExp (i6MovingHPL s [one] x) (i6MovingHPL s · x) (i6MovingRegExpand k v) := by
  induction k generalizing v with
  | zero => simp [i6MovingRegExpand, i6MovingEvalExp]
  | succ k ih =>
    have hsh := i6_movingHPL_mul hs [one] (List.replicate k one ++ v) hx
    rw [i6_moving_sum_shuffle_one_replicate (i6MovingHPL s · x)] at hsh
    have hk : (0 : ℝ) < k + 1 := by positivity
    let l := i6MovingHPL s [one] x
    have hH : i6MovingHPL s (List.replicate (k + 1) one ++ v) x =
        (l * i6MovingHPL s (List.replicate k one ++ v) x -
          ((i6MovingInsertOne v).map fun u =>
            i6MovingHPL s (List.replicate k one ++ u) x).sum) / (k + 1) := by
      rw [eq_div_iff hk.ne']
      linarith
    rw [hH, ih v, i6MovingRegExpand, i6MovingEvalExp_append]
    simp only [List.map_congr_left (fun u _ => ih u)]
    simp only [i6MovingEvalExp, List.map_map, List.flatMap, List.map_flatten, List.sum_flatten,
      Function.comp_def]
    push_cast
    have e1 : ∀ L : List I6MovingRegularTerm,
        (L.map fun t => (t.1 : ℝ) / (k + 1) * l ^ (t.2.1 + 1) * i6MovingHPL s t.2.2 x).sum =
          l / (k + 1) *
            (L.map fun t => (t.1 : ℝ) * l ^ t.2.1 * i6MovingHPL s t.2.2 x).sum := by
      intro L
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      ring
    have e2 : ∀ L : List I6MovingRegularTerm,
        (L.map fun t => -(t.1 : ℝ) / (k + 1) * l ^ t.2.1 * i6MovingHPL s t.2.2 x).sum =
          -1 / (k + 1) * (L.map fun t => (t.1 : ℝ) * l ^ t.2.1 * i6MovingHPL s t.2.2 x).sum := by
      intro L
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      ring
    simp only [← show l = i6MovingHPL s [one] x from rfl, e1, e2, List.sum_map_mul_left]
    field_simp
    ring

/-- A word as `1ᵏ · v` with `v` not starting with `1`. -/
def i6MovingSplitOnes : List I6MovingLetter → ℕ × List I6MovingLetter
  | one :: w => ((i6MovingSplitOnes w).1 + 1, (i6MovingSplitOnes w).2)
  | w => (0, w)

theorem i6MovingSplitOnes_spec : ∀ w : List I6MovingLetter,
    List.replicate (i6MovingSplitOnes w).1 one ++ (i6MovingSplitOnes w).2 = w ∧
      (i6MovingSplitOnes w).2.head? ≠ some one
  | [] => by simp [i6MovingSplitOnes]
  | I6MovingLetter.zero :: w => by simp [i6MovingSplitOnes]
  | I6MovingLetter.negShare :: w => by simp [i6MovingSplitOnes]
  | I6MovingLetter.negInvShare :: w => by simp [i6MovingSplitOnes]
  | one :: w => by
    obtain ⟨h1, h2⟩ := i6MovingSplitOnes_spec w
    refine ⟨?_, h2⟩
    simp only [i6MovingSplitOnes, List.replicate_succ, List.cons_append, h1]

theorem i6MovingSplitOnes_of_head_ne_one {w : List I6MovingLetter} (hw : w.head? ≠ some one) :
    i6MovingSplitOnes w = (0, w) := by
  match w, hw with
  | [], _ => rfl
  | I6MovingLetter.zero :: w, _ => rfl
  | I6MovingLetter.negShare :: w, _ => rfl
  | I6MovingLetter.negInvShare :: w, _ => rfl
  | one :: w, hw => simp at hw

/-- The expansion of `H(w)` in powers of `H(1)`. -/
def i6MovingRegExpandWord (w : List I6MovingLetter) : List I6MovingRegularTerm :=
  i6MovingRegExpand (i6MovingSplitOnes w).1 (i6MovingSplitOnes w).2

/-- Every harmonic polylogarithm is a polynomial in `H(1; x)` with coefficients harmonic
polylogarithms of words not starting with `1`. -/
theorem i6_moving_eq_regExpand {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    i6MovingHPL s w x =
      i6MovingEvalExp (i6MovingHPL s [one] x) (i6MovingHPL s · x) (i6MovingRegExpandWord w) := by
  conv_lhs => rw [← (i6MovingSplitOnes_spec w).1]
  exact i6_moving_replicate_one_append_eq hs _ _ hx

theorem head_ne_one_of_mem_i6MovingRegExpandWord (w : List I6MovingLetter) {t : I6MovingRegularTerm}
    (ht : t ∈ i6MovingRegExpandWord w) : t.2.2.head? ≠ some one :=
  head_ne_one_of_mem_i6MovingRegExpand (i6MovingSplitOnes_spec w).2 ht

/-- The shuffle-regularized value of `H(w)` at `1`: the expansion of `H(w)` in powers of
`H(1)` evaluated at `H(1) = 0` and `H(u) = H(u; 1)`. -/
noncomputable def i6MovingReg (s : ℝ) (w : List I6MovingLetter) : ℝ :=
  i6MovingEvalExp 0 (i6MovingHPL s · 1) (i6MovingRegExpandWord w)

/-- The regularized value is the ordinary one for words not starting with `1`. -/
theorem i6MovingReg_eq_hpl_one {s : ℝ} {w : List I6MovingLetter} (hw : w.head? ≠ some one) :
    i6MovingReg s w = i6MovingHPL s w 1 := by
  simp [i6MovingReg, i6MovingRegExpandWord, i6MovingSplitOnes_of_head_ne_one hw,
    i6MovingRegExpand, i6MovingEvalExp]


/-- The constant term of a polynomial is its only possible finite limit at an infinite argument. -/
theorem i6_polynomial_finite_limit {g : ℝ → ℝ} {l : Filter ℝ} [l.NeBot]
    {P : Polynomial ℝ} {c : ℝ} (hg : Tendsto g l atTop)
    (h : Tendsto (fun x => P.eval (g x)) l (𝓝 c)) : P.eval 0 = c := by
  by_cases hdeg : 0 < P.degree
  · have H := (P.abs_tendsto_atTop hdeg).comp hg
    have H₁ := H.eventually_gt_atTop (|c| + 1)
    have H₂ := h.abs.eventually_lt_const (show |c| < |c| + 1 by linarith)
    obtain ⟨x, hx₁, hx₂⟩ := (H₁.and H₂).exists
    exact False.elim (lt_asymm hx₁ hx₂)
  rw [P.eq_C_of_degree_le_zero (le_of_not_gt hdeg)] at h ⊢
  simp only [Polynomial.eval_C] at h ⊢
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- The same finite-limit criterion for an argument tending to minus infinity. -/
theorem i6_polynomial_finite_limit_bot {g : ℝ → ℝ} {l : Filter ℝ} [l.NeBot]
    {P : Polynomial ℝ} {c : ℝ} (hg : Tendsto g l atBot)
    (h : Tendsto (fun x => P.eval (g x)) l (𝓝 c)) : P.eval 0 = c := by
  have hg' : Tendsto (fun x => -g x) l atTop := tendsto_neg_atBot_atTop.comp hg
  have H := i6_polynomial_finite_limit (P := P.comp (-Polynomial.X)) hg' (by
      simpa only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_neg] using h)
  simpa only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_zero] using H

private noncomputable def i6_moving_reg_polynomial (s : ℝ) (w : List I6MovingLetter) :
    Polynomial ℝ :=
  ((i6MovingRegExpandWord w).map fun c =>
    Polynomial.monomial c.2.1 ((c.1 : ℝ) * i6MovingHPL s c.2.2 1)).sum

private theorem i6_moving_reg_poly_eval (s z : ℝ) (w : List I6MovingLetter) :
    (i6_moving_reg_polynomial s w).eval z =
      i6MovingEvalExp z (i6MovingHPL s · 1) (i6MovingRegExpandWord w) := by
  unfold i6_moving_reg_polynomial i6MovingEvalExp
  rw [Polynomial.eval_listSum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_def, Polynomial.eval_monomial]
  ring

private theorem i6_moving_reg_poly_remainder {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (w : List I6MovingLetter) :
    Tendsto (fun t => i6MovingHPL s w t - (i6_moving_reg_polynomial s w).eval (log (1 - t)))
      (𝓝[<] 1) (𝓝 0) := by
  let L := i6MovingRegExpandWord w
  have hh (c : I6MovingRegularTerm) (hc : c ∈ L) :
      Tendsto (fun t => (c.1 : ℝ) * (log (1 - t) ^ c.2.1 *
        (i6MovingHPL s c.2.2 t - i6MovingHPL s c.2.2 1))) (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero] using
      (i6_movingHPL_log_remainder hs c.2.2 (head_ne_one_of_mem_i6MovingRegExpandWord w hc)
        c.2.1).const_mul (c.1 : ℝ)
  have he := tendsto_list_sum L hh
  have hzero (l : List I6MovingRegularTerm) : (l.map (fun _ => (0 : ℝ))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  rw [hzero L] at he
  apply he.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  rw [i6_moving_reg_poly_eval, i6_moving_eq_regExpand hs w ht, i6_movingHPL_one_log hs ht]
  unfold i6MovingEvalExp
  change _ = (L.map fun c => (c.1 : ℝ) * log (1 - t) ^ c.2.1 * i6MovingHPL s c.2.2 t).sum -
    (L.map fun c => (c.1 : ℝ) * log (1 - t) ^ c.2.1 * i6MovingHPL s c.2.2 1).sum
  let f (c : I6MovingRegularTerm) := (c.1 : ℝ) * log (1 - t) ^ c.2.1 * i6MovingHPL s c.2.2 t
  let g (c : I6MovingRegularTerm) := (c.1 : ℝ) * log (1 - t) ^ c.2.1 * i6MovingHPL s c.2.2 1
  have he (c : I6MovingRegularTerm) : (c.1 : ℝ) * (log (1 - t) ^ c.2.1 *
      (i6MovingHPL s c.2.2 t - i6MovingHPL s c.2.2 1)) = f c - g c := by unfold f g; ring
  have hsum (l : List I6MovingRegularTerm) : (l.map (fun c => f c - g c)).sum =
      (l.map f).sum - (l.map g).sum := by
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [← hsum L]
  simp only [he]

private noncomputable def i6_moving_wordSum_poly (s : ℝ) :
    List (ℝ × List I6MovingLetter) → Polynomial ℝ
  | [] => 0
  | (c,w) :: ts => Polynomial.C c * i6_moving_reg_polynomial s w + i6_moving_wordSum_poly s ts

private theorem i6_moving_wordSum_remainder {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ws : List (ℝ × List I6MovingLetter)) :
    Tendsto (fun t => i6MovingWordSum s t ws -
      (i6_moving_wordSum_poly s ws).eval (log (1 - t))) (𝓝[<] 1) (𝓝 0) := by
  induction ws with
  | nil => simp only [i6MovingWordSum, i6_moving_wordSum_poly, Polynomial.eval_zero, sub_zero]
           exact tendsto_const_nhds
  | cons c cs ih =>
    obtain ⟨c,w⟩ := c
    have H := ((i6_moving_reg_poly_remainder hs w).const_mul c).add ih
    simp only [mul_zero, add_zero] at H
    apply H.congr
    intro t
    simp only [i6MovingWordSum, i6_moving_wordSum_poly, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C]
    ring

private theorem i6_moving_wordSum_poly_zero (s : ℝ) (ws : List (ℝ × List I6MovingLetter)) :
    (i6_moving_wordSum_poly s ws).eval 0 = (ws.map fun c => c.1 * i6MovingReg s c.2).sum := by
  induction ws with
  | nil => simp [i6_moving_wordSum_poly]
  | cons c cs ih =>
    obtain ⟨c,w⟩ := c
    simp only [i6_moving_wordSum_poly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, i6_moving_reg_poly_eval, ih, i6MovingReg, List.map_cons, List.sum_cons]

/-- A finite endpoint limit of a word sum equals its shuffle constant term. -/
theorem i6_moving_wordSum_limit_eq_reg {s c : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ws : List (ℝ × List I6MovingLetter))
    (hw : Tendsto (fun t => i6MovingWordSum s t ws) (𝓝[<] 1) (𝓝 c)) :
    c = (ws.map fun p => p.1 * i6MovingReg s p.2).sum := by
  have H := hw.sub (i6_moving_wordSum_remainder hs ws)
  have h : Tendsto (fun t => (i6_moving_wordSum_poly s ws).eval (log (1 - t)))
      (𝓝[<] 1) (𝓝 c) := by
    rw [sub_zero] at H
    apply H.congr
    intro t
    ring
  have he := i6_polynomial_finite_limit_bot
    (tendsto_log_nhdsGT_zero.comp QED.Polylog.tendsto_one_sub_nhdsLT_one) h
  rw [i6_moving_wordSum_poly_zero] at he
  exact he.symm

end QED.ThreeLoopE
