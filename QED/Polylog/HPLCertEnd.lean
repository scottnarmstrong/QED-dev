/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.HPLCertSeries
public import QED.Polylog.HPLCertTable
public import QED.Polylog.HPLRegular
public import QED.Polylog.HPLCalculus
import QED.Polylog.HPLLowWeight
import QED.Polylog.ExtraIntegrals

/-!
# Reflective HPL integrals: endpoint expansions of words and terms

In the chart `x = t` (`s = false`) or `x = 1 - t` (`s = true`), the expansion of a harmonic
polylogarithm as `t → 0⁺` is computed by recursion on the word: multiply by `±t` times the kernel
of the first letter and integrate termwise. The constant of integration is `0` at `x = 0`, and the
shuffle-regularized value at `x = 1`, read off `QED.Polylog.HPL.regExpandWord` and the table
`QED.Polylog.HPL.hplCertTable`.

## Main definitions

* `QED.Polylog.HPL.hplCertWord`: the expansion of a word.
* `QED.Polylog.HPL.HplCertTerm`: a constant times a polynomial times negative powers of `x`,
  `1 - x`, `1 + x`, times one word; `HplCertTerm.val` is its value.
* `QED.Polylog.HPL.hplCertEnd`: the expansion of `tᴹ` times a sum of terms.

## Main results

* `QED.Polylog.HPL.hplCertWord_exp`, `QED.Polylog.HPL.hplCertEnd_exp`: their correctness.
-/

@[expose] public section

open Real Set Filter Topology QED.Algebra.IBPCert

namespace QED.Polylog.HPL

open Letter

/-- The chart at the endpoint `0` (`s = false`) or `1` (`s = true`). -/
def hplCertChart (s : Bool) (t : ℝ) : ℝ := bif s then 1 - t else t

theorem hplCertChart_mem (s : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    hplCertChart s t ∈ Ioo (0 : ℝ) 1 := by
  cases s
  · exact ⟨ht.1, by simp only [hplCertChart, Bool.cond_false]; linarith [ht.2]⟩
  · constructor <;> simp only [hplCertChart, Bool.cond_true] <;> linarith [ht.1, ht.2]

/-- The kernel of a letter in a chart, as `α / (1 - β t)`; `none` for the pole `±1 / t`. -/
def hplCertGeo : Bool → Letter → Option (HplCertQ × HplCertQ)
  | false, zero => none
  | false, one => some (⟨1, 0⟩, ⟨1, 0⟩)
  | false, negOne => some (⟨1, 0⟩, ⟨-1, 0⟩)
  | true, zero => some (⟨1, 0⟩, ⟨1, 0⟩)
  | true, one => none
  | true, negOne => some (⟨1, 1⟩, ⟨1, 1⟩)

theorem hplCertGeo_none {s : Bool} {a : Letter} (h : hplCertGeo s a = none) (t : ℝ) :
    a.kernel (hplCertChart s t) = t⁻¹ := by
  cases s <;> cases a <;> simp [hplCertGeo, hplCertChart] at h ⊢

theorem hplCertGeo_some {s : Bool} {a : Letter} {α β : HplCertQ}
    (h : hplCertGeo s a = some (α, β)) : |α.val| ≤ 1 ∧ |β.val| ≤ 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) (1 / 2), a.kernel (hplCertChart s t) = α.val * (1 - β.val * t)⁻¹ := by
  cases s <;> cases a <;> simp only [hplCertGeo, reduceCtorEq, Option.some.injEq,
    Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    refine ⟨by norm_num [HplCertQ.val, abs_le], by norm_num [HplCertQ.val, abs_le],
      fun t ht => ?_⟩ <;>
    norm_num [HplCertQ.val, hplCertChart]
  rw [show 1 + (1 - t) = 2 * (1 - 1 / 2 * t) by ring, mul_inv]
  norm_num

/-- The expansion of `t` times the kernel of `a` times a function with expansion `S`. -/
def hplCertTimes (s : Bool) (a : Letter) (S : HplCertS) : HplCertS :=
  match hplCertGeo s a with
  | none => S
  | some (α, β) => (S.geom α β []).shift []

theorem hplCertTimes_exp (s : Bool) (a : Letter) {M : ℕ} {f : ℝ → ℝ} {S : HplCertS}
    (hf : HplCertExp M f S) :
    HplCertExp M (fun t => t * (a.kernel (hplCertChart s t) * f t)) (hplCertTimes s a S) := by
  unfold hplCertTimes
  cases h : hplCertGeo s a with
  | none =>
    refine hf.congr fun t ht => ?_
    rw [hplCertGeo_none h, ← mul_assoc, mul_inv_cancel₀ ht.1.ne', one_mul]
  | some p =>
    obtain ⟨α, β⟩ := p
    obtain ⟨hα, hβ, hk⟩ := hplCertGeo_some h
    exact (hf.geom α β hα hβ).shift.congr fun t ht => by rw [hk t ht]

/-! ### Regularized constants -/

/-- A rational number of `regExpand`. -/
def hplCertRat (c : ℚ) : HplCertQ := ⟨c.num, c.den - 1⟩

theorem hplCertRat_val (c : ℚ) : (hplCertRat c).val = (c : ℝ) := by
  have h : ((c.den - 1 : ℕ) : ℝ) + 1 = c.den := by exact_mod_cast Nat.sub_add_cancel c.pos
  rw [hplCertRat, HplCertQ.val, h, ← Rat.cast_def]

/-- The constant term of an expansion of `regExpand`, evaluated with the table. -/
def hplCertRegSum : List (ℚ × ℕ × List Letter) → HplCertK
  | [] => []
  | (c, 0, u) :: L =>
    HplCertK.add (HplCertK.smul (hplCertRat c) ((hplCertTable.get u).getD [])) (hplCertRegSum L)
  | (_, _ + 1, _) :: L => hplCertRegSum L

theorem hplCertRegSum_val : ∀ L : List (ℚ × ℕ × List Letter),
    (L.all fun t => (hplCertTable.get t.2.2).isSome) = true →
    (hplCertRegSum L).val = evalExp 0 (hpl · 1) L
  | [], _ => by simp [hplCertRegSum, evalExp]
  | (c, 0, u) :: L, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.1
    have ih := hplCertRegSum_val L h.2
    simp only [evalExp] at ih
    simp [hplCertRegSum, evalExp, HplCertK.val_add, HplCertK.val_smul, hplCertRat_val, hv, ih,
      hplCertTable_sound hv]
  | (c, j + 1, u) :: L, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := hplCertRegSum_val L h.2
    simp only [evalExp] at ih
    simp [hplCertRegSum, evalExp, ih]

/-- The constant of integration of a nonempty word. -/
def hplCertConst (s : Bool) (w : List Letter) : HplCertK :=
  bif s then hplCertRegSum (regExpandWord w) else []

/-- Whether the table covers the constants of a word. -/
def hplCertCovered (s : Bool) : List Letter → Bool
  | [] => true
  | a :: w => (bif s then
      (regExpandWord (a :: w)).all fun t => (hplCertTable.get t.2.2).isSome else true) &&
      hplCertCovered s w

/-- The deviation of a convergent word from its value at `1` is `O(√t)`. -/
theorem hplCert_rem_one {u : List Letter} (hu : u.head? ≠ some one) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) (1 / 2), |hpl u (1 - t) - hpl u 1| ≤ C * √t := by
  cases u with
  | nil => exact ⟨0, le_rfl, fun t _ => by simp⟩
  | cons a u =>
    have ha : a ≠ one := by simpa using hu
    obtain ⟨C, hC, hb⟩ := abs_hpl_le_one_sub_rpow u (ε := 1 / 2) (by norm_num)
    set h : ℝ → ℝ := fun t => -(t * (a.kernel (1 - t) * hpl u (1 - t)))
    have hh : HplCertExp 0 h [[]] := by
      refine ⟨rfl, 2 * C, by positivity, fun t ht => ?_⟩
      have h1 := hb (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h2 := abs_kernel_le_two ha (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [sub_sub_cancel] at h1
      have h3 : t * t ^ (-(1 / 2) : ℝ) = √t := by
        rw [sqrt_eq_rpow, ← rpow_one_add' ht.1.le (by norm_num)]; norm_num
      simp only [h, HplCertS.val, HplCertL.val, hplCertEval, mul_zero, add_zero, sub_zero, abs_neg,
        abs_mul, abs_of_pos ht.1, pow_zero, one_mul]
      calc t * (|a.kernel (1 - t)| * |hpl u (1 - t)|) ≤ t * (2 * (C * t ^ (-(1 / 2) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)) ht.1.le
        _ = 2 * C * (t * t ^ (-(1 / 2) : ℝ)) := by ring
        _ = 2 * C * √t := by rw [h3]
    have H := hh.int (f := fun t => hpl (a :: u) (1 - t) - hpl (a :: u) 1) [] (Q := 0)
      (fun t ht => by
        have hx : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        refine (((hasDerivAt_hpl_cons a u hx).scomp t
          ((hasDerivAt_id' t).const_sub 1)).sub_const _).congr_deriv ?_
        have := ht.1.ne'
        simp only [h, smul_eq_mul]; field_simp)
      (by simp) (by
        simpa using ((tendsto_hpl_one ha u).comp tendsto_one_sub_nhdsGT_zero).sub_const
          (hpl (a :: u) 1))
    obtain ⟨-, D, hD, hb'⟩ := H
    refine ⟨D, hD, fun t ht => ?_⟩
    have := hb' t ht
    simpa [HplCertS.int, HplCertS.intTail, HplCertL.int0, HplCertS.val, HplCertL.val,
      hplCertEval] using this

theorem hplCert_rem_one_log {u : List Letter} (hu : u.head? ≠ some one) (j : ℕ) :
    Tendsto (fun t => (-log t) ^ j * (hpl u (1 - t) - hpl u 1)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := hplCert_rem_one hu
  obtain ⟨D, hD, h'⟩ := abs_log_pow_le j (δ := 1 / 4) (by norm_num)
  refine tendsto_zero_of_abs_le_rpow (C := D * C) (r := 1 / 4) (b := 1 / 4) (by norm_num)
    (by norm_num) fun t ht => ?_
  have h1 := h t ⟨ht.1, by linarith [ht.2]⟩
  have h2 := h' t ⟨ht.1, by linarith [ht.2]⟩
  rw [abs_mul, abs_pow, abs_neg]
  calc |log t| ^ j * |hpl u (1 - t) - hpl u 1| ≤ D * t ^ (-(1 / 4) : ℝ) * (C * √t) :=
        mul_le_mul h2 h1 (abs_nonneg _) (by have := ht.1; positivity)
    _ = D * C * (t ^ (-(1 / 4) : ℝ) * t ^ (1 / 2 : ℝ)) := by rw [sqrt_eq_rpow]; ring
    _ = D * C * t ^ (1 / 4 : ℝ) := by rw [← rpow_add ht.1]; norm_num

/-- `evalExp` as a polynomial in `H(1)`. -/
noncomputable def hplCertRegPoly (L : List (ℚ × ℕ × List Letter)) : Polynomial ℝ :=
  (L.map fun t => Polynomial.C ((t.1 : ℝ) * hpl t.2.2 1) * Polynomial.X ^ t.2.1).sum

theorem hplCertRegPoly_eval (y : ℝ) (L : List (ℚ × ℕ × List Letter)) :
    (hplCertRegPoly L).eval y = evalExp y (hpl · 1) L := by
  induction L with
  | nil => simp [hplCertRegPoly, evalExp]
  | cons t L ih =>
    simp only [hplCertRegPoly, evalExp, List.map_cons, List.sum_cons, Polynomial.eval_add] at ih ⊢
    rw [ih]; simp; ring

theorem hplCert_limit (s : Bool) {w : List Letter} (hw : w ≠ [])
    (hc : hplCertCovered s w = true) :
    ∃ Q : Polynomial ℝ, Q.eval 0 = (hplCertConst s w).val ∧
      Tendsto (fun t => hpl w (hplCertChart s t) - Q.eval (-log t)) (𝓝[>] 0) (𝓝 0) := by
  cases s with
  | false =>
    by_cases hz : AllZero w
    · refine ⟨Polynomial.C ((-1) ^ w.length / (w.length.factorial : ℝ)) *
        Polynomial.X ^ w.length, ?_, ?_⟩
      · simp [hplCertConst, hw]
      · refine tendsto_const_nhds.congr fun t => ?_
        have h1 : (-1 : ℝ) ^ w.length * (-1) ^ w.length = 1 := by rw [← mul_pow]; simp
        simp only [hplCertChart, Bool.cond_false, hpl_of_allZero hz, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [neg_pow (log t)]
        linear_combination (log t ^ w.length / (w.length.factorial : ℝ)) * h1
    · exact ⟨0, by simp [hplCertConst], by simpa [hplCertChart] using tendsto_hpl_zero hz⟩
  | true =>
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hw
    simp only [hplCertCovered, Bool.cond_true, Bool.and_eq_true] at hc
    refine ⟨hplCertRegPoly (regExpandWord (a :: w)), ?_, ?_⟩
    · rw [hplCertRegPoly_eval, hplCertConst, Bool.cond_true, hplCertRegSum_val _ hc.1]
    · have hsum : ∀ L : List (ℚ × ℕ × List Letter), (∀ t ∈ L, t.2.2.head? ≠ some one) →
          Tendsto (fun t => evalExp (-log t) (hpl · (1 - t)) L -
            evalExp (-log t) (hpl · 1) L) (𝓝[>] 0) (𝓝 0) := by
        intro L
        induction L with
        | nil => intro _; simp [evalExp]
        | cons p L ih =>
          intro h
          have h1 := ((hplCert_rem_one_log (h p (by simp)) p.2.1).const_mul (p.1 : ℝ)).add
            (ih fun t ht => h t (by simp [ht]))
          simp only [mul_zero, add_zero] at h1
          refine h1.congr fun t => ?_
          simp only [evalExp, List.map_cons, List.sum_cons]; ring
      refine (hsum _ fun t => head_ne_one_of_mem_regExpandWord (a :: w)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have hx : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [hplCertRegPoly_eval, hplCertChart, Bool.cond_true, hpl_eq_regExpand (a :: w) hx,
        hpl_one hx, sub_sub_cancel]

/-! ### Words -/

/-- The expansion of a word in a chart, to order `M`. -/
def hplCertWord (s : Bool) (M : ℕ) : List Letter → HplCertS
  | [] => [[(1, ⟨1, 0⟩)]] :: List.replicate M []
  | a :: w =>
    let S := hplCertTimes s a (hplCertWord s M w)
    (bif s then S.smul ⟨-1, 0⟩ else S).int (hplCertConst s (a :: w))

theorem hplCertWord_exp (s : Bool) (M : ℕ) : ∀ w : List Letter, hplCertCovered s w = true →
    HplCertExp M (fun t => hpl w (hplCertChart s t)) (hplCertWord s M w)
  | [], _ => by
    refine ⟨by simp [hplCertWord], 0, le_rfl, fun t _ => ?_⟩
    have h := hplCertEval_replicate (v := HplCertL.val (log t)) (a := []) rfl t [] M
    rw [List.append_nil] at h
    simp [hplCertWord, HplCertS.val, hplCertEval, h, HplCertL.val, HplCertQ.val]
  | a :: w, hc => by
    have hw := hplCertWord_exp s M w (by
      simp only [hplCertCovered, Bool.and_eq_true] at hc; exact hc.2)
    obtain ⟨Q, hQ, hl⟩ := hplCert_limit s (List.cons_ne_nil a w) hc
    have h1 := hplCertTimes_exp s a hw
    cases s with
    | false =>
      refine h1.int _ (fun t ht => ?_) hQ hl
      refine (hasDerivAt_hpl_cons a w (hplCertChart_mem false ht)).congr_deriv ?_
      have := ht.1.ne'
      field_simp
    | true =>
      refine (h1.smul ⟨-1, 0⟩).int _ (fun t ht => ?_) hQ hl
      refine ((hasDerivAt_hpl_cons a w (hplCertChart_mem true ht)).scomp t
        ((hasDerivAt_id' t).const_sub 1)).congr_deriv ?_
      have := ht.1.ne'
      simp only [HplCertQ.val, smul_eq_mul]
      push_cast
      field_simp
      ring

/-! ### Terms -/

/-- A term `C · p(x) · x⁻ᵃ (1 - x)⁻ᵇ (1 + x)⁻ᶜ · H(w; x)`. -/
structure HplCertTerm where
  /-- The constant `C`. -/
  coef : HplCertK
  /-- The polynomial `p`, constant term first. -/
  poly : Poly
  /-- The order `a` of the pole at `0`. -/
  e0 : ℕ
  /-- The order `b` of the pole at `1`. -/
  e1 : ℕ
  /-- The order `c` of the pole at `-1`. -/
  en : ℕ
  /-- The word `w`. -/
  word : List Letter

namespace HplCertTerm

/-- The rational function of a term. -/
noncomputable def rat (T : HplCertTerm) (x : ℝ) : ℝ :=
  T.coef.val * Poly.eval x T.poly * x⁻¹ ^ T.e0 * (1 - x)⁻¹ ^ T.e1 * (1 + x)⁻¹ ^ T.en

/-- The value of a term. -/
noncomputable def val (T : HplCertTerm) (x : ℝ) : ℝ := T.rat x * hpl T.word x

/-- The order of the pole at the endpoint of a chart. -/
def pole (s : Bool) (T : HplCertTerm) : ℕ := bif s then T.e1 else T.e0

end HplCertTerm

/-- The product by `xⁿ`-free kernels: multiply `n` times by the kernel of a regular letter. -/
def hplCertGeoPow (s : Bool) (a : Letter) : ℕ → HplCertS → HplCertS
  | 0, S => S
  | n + 1, S =>
    match hplCertGeo s a with
    | none => S
    | some (α, β) => (hplCertGeoPow s a n S).geom α β []

theorem hplCertGeoPow_exp {s : Bool} {a : Letter} (ha : (hplCertGeo s a).isSome = true) {M : ℕ}
    {f : ℝ → ℝ} {S : HplCertS} (hf : HplCertExp M f S) : ∀ n,
    HplCertExp M (fun t => a.kernel (hplCertChart s t) ^ n * f t) (hplCertGeoPow s a n S)
  | 0 => by simpa [hplCertGeoPow] using hf
  | n + 1 => by
    obtain ⟨⟨α, β⟩, h⟩ := Option.isSome_iff_exists.1 ha
    obtain ⟨hα, hβ, hk⟩ := hplCertGeo_some h
    simp only [hplCertGeoPow, h]
    refine ((hplCertGeoPow_exp ha hf n).geom α β hα hβ).congr fun t ht => ?_
    rw [← hk t ht, pow_succ]; ring

/-- The product by the coordinate `x` of the chart. -/
def hplCertX (s : Bool) (S : HplCertS) : HplCertS :=
  bif s then S.add ((S.shift []).smul ⟨-1, 0⟩) else S.shift []

/-- The product by a polynomial in `x`. -/
def hplCertPoly (s : Bool) (S : HplCertS) : Poly → HplCertS
  | [] => S.smul ⟨0, 0⟩
  | [a] => S.smul ⟨a, 0⟩
  | a :: p => (S.smul ⟨a, 0⟩).add (hplCertX s (hplCertPoly s S p))

theorem hplCertPoly_exp (s : Bool) {M : ℕ} {f : ℝ → ℝ} {S : HplCertS} (hf : HplCertExp M f S) :
    ∀ p : Poly, HplCertExp M (fun t => Poly.eval (hplCertChart s t) p * f t) (hplCertPoly s S p)
  | [] => (hf.smul ⟨0, 0⟩).congr fun t _ => by simp [HplCertQ.val]
  | [a] => (hf.smul ⟨a, 0⟩).congr fun t _ => by simp [HplCertQ.val]
  | a :: b :: p => by
    have ih := hplCertPoly_exp s hf (b :: p)
    have h1 := hf.smul ⟨a, 0⟩
    cases s with
    | false =>
      refine (h1.add ih.shift).congr fun t _ => ?_
      rw [Poly.eval_cons _ a]
      simp only [HplCertQ.val, hplCertChart, Bool.cond_false]; push_cast; ring
    | true =>
      refine (h1.add (ih.add (ih.shift.smul ⟨-1, 0⟩))).congr fun t _ => ?_
      rw [Poly.eval_cons _ a]
      simp only [HplCertQ.val, hplCertChart, Bool.cond_true]; push_cast; ring

/-- The expansion of `tᵉ` times a term, `e` its pole order at the endpoint. -/
def HplCertTerm.series (s : Bool) (T : HplCertTerm) : HplCertS :=
  (hplCertGeoPow s negOne T.en (hplCertGeoPow s (bif s then zero else one)
    (bif s then T.e0 else T.e1)
      (hplCertPoly s (hplCertWord s (T.pole s) T.word) T.poly))).mul T.coef

theorem HplCertTerm.series_exp (s : Bool) (T : HplCertTerm)
    (hc : hplCertCovered s T.word = true) :
    HplCertExp (T.pole s) (fun t => t ^ T.pole s * T.val (hplCertChart s t)) (T.series s) := by
  have h1 := hplCertPoly_exp s (hplCertWord_exp s (T.pole s) T.word hc) T.poly
  cases s with
  | false =>
    refine ((hplCertGeoPow_exp (s := false) (a := negOne) rfl
      (hplCertGeoPow_exp (s := false) (a := one) rfl h1 T.e1) T.en).mul T.coef).congr
        fun t ht => ?_
    have : t ^ T.e0 * t⁻¹ ^ T.e0 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.1.ne', one_pow]
    simp only [pole, val, rat, hplCertChart, Bool.cond_false, kernel_one, kernel_negOne]
    linear_combination (T.coef.val * Poly.eval t T.poly * (1 - t)⁻¹ ^ T.e1 * (1 + t)⁻¹ ^ T.en *
      hpl T.word t) * this
  | true =>
    refine ((hplCertGeoPow_exp (s := true) (a := negOne) rfl
      (hplCertGeoPow_exp (s := true) (a := zero) rfl h1 T.e0) T.en).mul T.coef).congr
        fun t ht => ?_
    have : t ^ T.e1 * t⁻¹ ^ T.e1 = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.1.ne', one_pow]
    simp only [pole, val, rat, hplCertChart, Bool.cond_true, kernel_zero, kernel_negOne,
      sub_sub_cancel]
    linear_combination (T.coef.val * Poly.eval (1 - t) T.poly * (1 - t)⁻¹ ^ T.e0 *
      (1 + (1 - t))⁻¹ ^ T.en * hpl T.word (1 - t)) * this

/-- The sum of the values of a list of terms. -/
noncomputable def hplCertVal (L : List HplCertTerm) (x : ℝ) : ℝ := (L.map fun T => T.val x).sum

@[simp] theorem hplCertVal_nil (x : ℝ) : hplCertVal [] x = 0 := rfl

@[simp] theorem hplCertVal_cons (T : HplCertTerm) (L : List HplCertTerm) (x : ℝ) :
    hplCertVal (T :: L) x = T.val x + hplCertVal L x := rfl

theorem hplCertVal_append (L K : List HplCertTerm) (x : ℝ) :
    hplCertVal (L ++ K) x = hplCertVal L x + hplCertVal K x := by simp [hplCertVal]

/-- The expansion of `tᴹ` times a sum of terms. -/
def hplCertEnd (s : Bool) (M : ℕ) : List HplCertTerm → HplCertS
  | [] => List.replicate (M + 1) []
  | T :: L => HplCertS.add (List.replicate (M - T.pole s) [] ++ T.series s) (hplCertEnd s M L)

/-- Whether the pole orders are at most `M` and the table covers the words. -/
def hplCertEndOk (s : Bool) (M : ℕ) (L : List HplCertTerm) : Bool :=
  L.all fun T => Nat.ble (T.pole s) M && hplCertCovered s T.word

theorem hplCertEnd_exp (s : Bool) (M : ℕ) : ∀ L : List HplCertTerm,
    hplCertEndOk s M L = true →
    HplCertExp M (fun t => t ^ M * hplCertVal L (hplCertChart s t)) (hplCertEnd s M L)
  | [], _ => by
    refine ⟨by simp [hplCertEnd], 0, le_rfl, fun t _ => ?_⟩
    have h := hplCertEval_replicate (v := HplCertL.val (log t)) (a := []) rfl t [] (M + 1)
    rw [List.append_nil] at h
    simp [hplCertEnd, HplCertS.val, h, hplCertEval]
  | T :: L, hok => by
    simp only [hplCertEndOk, List.all_cons, Bool.and_eq_true] at hok
    have hM := Nat.sub_add_cancel (Nat.le_of_ble_eq_true hok.1.1)
    have h1 := (T.series_exp s hok.1.2).pad (M - T.pole s)
    rw [hM] at h1
    refine (h1.add (hplCertEnd_exp s M L hok.2)).congr fun t _ => ?_
    rw [hplCertVal_cons, mul_add, ← mul_assoc, ← pow_add, hM]

end QED.Polylog.HPL
