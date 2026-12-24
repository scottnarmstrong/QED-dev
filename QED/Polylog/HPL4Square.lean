/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPL4Image
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The substitution `y ↦ y²` in harmonic polylogarithms

The map `y ↦ y²` of `(0, 1)` pulls the kernels of the letters `0, 1, -1` back to combinations of
the kernels of the five letters `0, 1, -1, qa, qb`:
`dlog (y²) = 2 dy/y`, `d(y²)/(1 - y²) = dy/(1 - y) - dy/(1 + y)` and
`d(y²)/(1 + y²) = 2 y dy/(1 + y²)`.
Hence `H(w; y²)` is, for every word `w` over `{0, 1, -1}` and `0 < y < 1`, the signed sum of the
words obtained by replacing each letter by one of its images. Trailing zeros are allowed, since
`log (y²) = 2 log y`.

At `y = 1` the same identity holds for every word that does not start with `1`. A word that
starts with `1` has no value at `1`, and the letterwise rule fails for its shuffle-regularized
value `hplReg` (terms with `log 2`); `hplReg w` is expanded first in words that do not start
with `1` (`regExpandWord`), and the rule is applied to these.

## Main definitions

* `QED.Polylog.HPL4.sqLetter`, `QED.Polylog.HPL4.sqImage`: the images of a letter and of a word.
* `QED.Polylog.HPL4.sqRegImage`: the combination for the regularized value of any word.

## Main results

* `QED.Polylog.HPL4.hpl_sq_eq`: `H(w; y²)` on `(0, 1)`, for every word.
* `QED.Polylog.HPL4.hpl_one_eq_sqImage`: the value at `1` for a word that does not start with `1`.
* `QED.Polylog.HPL4.hplReg_eq_sqRegImage`: the regularized value at `1` for every word.
-/

@[expose] public section

open Real Set Filter Topology
open QED.Polylog.HPL

namespace QED.Polylog.HPL4

open Letter4

/-- The images of a letter under `y ↦ y²`: `0 ↦ 2 · 0`, `1 ↦ 1 - (-1)`, `-1 ↦ 2 · qb`. -/
def sqLetter : Letter → List (ℤ × Letter4)
  | .zero => [(2, zero)]
  | .one => [(1, one), (-1, negOne)]
  | .negOne => [(2, qb)]

/-- The image of a word under `y ↦ y²`, letter by letter. -/
def sqImage (w : List Letter) : List (ℤ × List Letter4) := wordImage sqLetter w

/-- The pullback of the kernels. -/
theorem sqLetter_kernel (c : Letter) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((sqLetter c).map fun p => (p.1 : ℝ) * p.2.kernel x).sum = c.kernel (x ^ 2) * (2 * x) := by
  have h0 : x ≠ 0 := hx.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have h2 : 1 + x ≠ 0 := by linarith [hx.1]
  have h3 : 1 + x ^ 2 ≠ 0 := by positivity
  have h4 : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    exact mul_ne_zero h1 h2
  cases c <;> simp only [sqLetter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    kernel_zero, kernel_one, kernel_negOne, kernel_qb, Letter.kernel_zero, Letter.kernel_one,
    Letter.kernel_negOne]
  · field_simp
    norm_num
  · push_cast
    field_simp
    ring
  · push_cast
    ring

theorem sqImage_of_allZero : ∀ {w : List Letter}, AllZero w →
    sqImage w = [(2 ^ w.length, List.replicate w.length zero)]
  | [], _ => rfl
  | c :: w, h => by
    obtain ⟨rfl, hw⟩ := allZero_cons.1 h
    have ih := sqImage_of_allZero hw
    simp only [sqImage] at ih
    simp [sqImage, wordImage, sqLetter, ih, pow_succ', List.replicate_succ]

/-- The image of a word with a nonzero letter has no all-zero word. -/
theorem not_zeros_of_mem_sqImage : ∀ {w : List Letter}, ¬AllZero w →
    ∀ r ∈ sqImage w, ¬MwordZeros zero r.2
  | [], h, _, _ => absurd allZero_nil h
  | c :: w, h, r, hr => by
    obtain ⟨p, hp, r', hr', rfl⟩ := mem_wordImage_cons hr
    simp only [mwordZeros_cons, not_and]
    intro h0
    cases c with
    | zero => exact not_zeros_of_mem_sqImage (fun hw => h (allZero_cons.2 ⟨rfl, hw⟩)) r' hr'
    | one => simp only [sqLetter, List.mem_cons, List.not_mem_nil, or_false] at hp
             rcases hp with rfl | rfl <;> cases h0
    | negOne => simp only [sqLetter, List.mem_singleton] at hp
                subst hp
                cases h0

/-- The words of the image do not start with `1` if the word does not. -/
theorem head_ne_one_of_mem_sqImage {w : List Letter} (hw : w.head? ≠ some .one)
    {r : ℤ × List Letter4} (hr : r ∈ sqImage w) : r.2.head? ≠ some one := by
  cases w with
  | nil => simp only [sqImage, wordImage, List.mem_singleton] at hr; subst hr; simp
  | cons c w =>
    obtain ⟨p, hp, r', -, rfl⟩ := mem_wordImage_cons hr
    cases c with
    | zero => simp only [sqLetter, List.mem_singleton] at hp; subst hp; simp
    | one => simp at hw
    | negOne => simp only [sqLetter, List.mem_singleton] at hp; subst hp; simp

theorem sq_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : x ^ 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos hx.1 2, pow_lt_one₀ hx.1.le hx.2 two_ne_zero⟩

/-- **The pullback `y ↦ y²`.** For every word `w` over `{0, 1, -1}` and `0 < x < 1`,
`H(w; x²) = ∑_{(k, w') ∈ sqImage w} k H(w'; x)`. -/
theorem hpl_sq_eq : ∀ (w : List Letter) {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 →
    hpl w (x ^ 2) = hpl4Eval (sqImage w) x
  | [], x, _ => by simp [sqImage, wordImage]
  | c :: w, x, hx => by
    by_cases hz : AllZero (c :: w)
    · rw [sqImage_of_allZero hz, hpl4Eval_cons, hpl4Eval_nil, add_zero, hpl_of_allZero hz, hpl4,
        mwordK_of_zeros fun a ha => List.eq_of_mem_replicate ha, List.length_replicate, log_pow]
      push_cast
      ring
    · have hd : ∀ y ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun y => hpl (c :: w) (y ^ 2) - hpl4Eval (sqImage (c :: w)) y) 0 y := by
        intro y hy
        have hq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
        have h1 : HasDerivAt (fun z : ℝ => hpl (c :: w) (z ^ 2))
            (c.kernel (y ^ 2) * hpl w (y ^ 2) * (2 * y)) y :=
          HasDerivAt.comp (h₂ := hpl (c :: w)) (h := fun z : ℝ => z ^ 2) y
            (hasDerivAt_hpl_cons c w (sq_mem_Ioo hy)) hq
        have h2 := hasDerivAt_hpl4Eval_wordImage sqLetter c w hy
        refine (h1.sub h2).congr_deriv ?_
        rw [sqLetter_kernel c hy, hpl_sq_eq w hy, sqImage]
        ring
      have hsq : Tendsto (fun y : ℝ => y ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Tendsto (fun y : ℝ => y ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
          rw [zero_pow two_ne_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y) using pow_pos hy 2
      have hl := ((tendsto_hpl_zero hz).comp hsq).sub
        (tendsto_hpl4Eval_zero _ (not_zeros_of_mem_sqImage hz))
      rw [sub_zero] at hl
      exact sub_eq_zero.1 (eq_of_hasDerivAt_zero_of_tendsto_right zero_lt_one hd hl x hx)

/-- **The pullback `y ↦ y²` at `1`.** For a word `w` over `{0, 1, -1}` that does not start with
`1` (trailing zeros are allowed), `H(w; 1) = ∑_{(k, w') ∈ sqImage w} k H(w'; 1)`. -/
theorem hpl_one_eq_sqImage {w : List Letter} (hw : w.head? ≠ some .one) :
    hpl w 1 = hpl4Eval (sqImage w) 1 := by
  have hsq : Tendsto (fun y : ℝ => y ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun y : ℝ => y ^ 2) (𝓝 1) (𝓝 (1 ^ 2)) := (continuous_pow 2).tendsto 1
      rw [one_pow] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with y hy
        using (sq_mem_Ioo hy).2
  refine tendsto_nhds_unique ((tendsto_hpl_of_head_ne_one hw).comp hsq)
    ((tendsto_hpl4Eval_one _ fun r hr => head_ne_one_of_mem_sqImage hw hr).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  exact (hpl_sq_eq w hx).symm

/-- The combination of words in five letters for the regularized value `hplReg w`: the terms
without `H(1)` of `regExpandWord w`, each word replaced by its image. -/
def sqRegImage (w : List Letter) : List (ℚ × List Letter4) :=
  ((regExpandWord w).filter fun t => t.2.1 = 0).flatMap fun t =>
    (sqImage t.2.2).map fun r => (t.1 * (r.1 : ℚ), r.2)

/-- **The pullback `y ↦ y²` for regularized values.** For every word `w` over `{0, 1, -1}`,
`hplReg w = ∑_{(q, w') ∈ sqRegImage w} q H(w'; 1)`; no `w'` starts with `1`. -/
theorem hplReg_eq_sqRegImage (w : List Letter) :
    hplReg w = ((sqRegImage w).map fun r => (r.1 : ℝ) * hpl4 r.2 1).sum := by
  have key : ∀ L : List (ℚ × ℕ × List Letter), (∀ t ∈ L, t.2.2.head? ≠ some .one) →
      evalExp 0 (hpl · 1) L = (((L.filter fun t => t.2.1 = 0).flatMap fun t =>
        (sqImage t.2.2).map fun r => (t.1 * (r.1 : ℚ), r.2)).map
          fun r : ℚ × List Letter4 => (r.1 : ℝ) * hpl4 r.2 1).sum := by
    intro L hL
    induction L with
    | nil => simp [evalExp]
    | cons t L ih =>
      have ih' := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
      have ht := hpl_one_eq_sqImage (hL t List.mem_cons_self)
      rw [← List.singleton_append, evalExp_append, ih']
      by_cases h0 : t.2.1 = 0
      · rw [List.singleton_append, List.filter_cons_of_pos (by simpa using h0),
          List.flatMap_cons, List.map_append, List.sum_append]
        congr 1
        simp only [evalExp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, pow_zero,
          mul_one, add_zero, ht, hpl4Eval, List.map_map, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
        simp only [Function.comp_apply]
        push_cast
        ring
      · rw [List.singleton_append, List.filter_cons_of_neg (by simpa using h0)]
        simp [evalExp, h0]
  exact key _ fun t ht => head_ne_one_of_mem_regExpandWord w ht

theorem head_ne_one_of_mem_sqRegImage (w : List Letter) {r : ℚ × List Letter4}
    (hr : r ∈ sqRegImage w) : r.2.head? ≠ some one := by
  simp only [sqRegImage, List.mem_flatMap, List.mem_filter, List.mem_map] at hr
  obtain ⟨t, ⟨ht, -⟩, s, hs, rfl⟩ := hr
  exact head_ne_one_of_mem_sqImage (head_ne_one_of_mem_regExpandWord w ht) hs

end QED.Polylog.HPL4

end
