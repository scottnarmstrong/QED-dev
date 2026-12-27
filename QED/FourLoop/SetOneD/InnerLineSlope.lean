/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerForm
import QED.FourLoop.SetOneD.TraceMassPhoton
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The derivative of a loop in the parameter of a line

For words with at most one photon the matrix of the quadratic form depends on four sums over the
electron lines only. In these sums the rate, the covariances and the means are explicit rational
functions (`cov_two`, `mean_two`, `rate_two`), and their derivatives in the parameter of the line
`j` are products of covariances and means with the line `j`. Since `cov` is half the inverse of the
matrix, each derivative of the determinant, of a covariance and of a mean has a factor two.

`loopPart_deriv`: the derivative of `loopPart` for the table `T` in the parameter of the line `j`
is `loopPart` for the table `cutTable j T`, if the products in `T` have at most two factors.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### The rational functions -/

namespace Two

variable (τ T X E Y a b ε : ℝ)

/-- The determinant, with the photon parameter `τ`, the sum `T` of all electron parameters and the
sum `X` of those inside the photon. -/
def det : ℝ := T * (τ + X) - X ^ 2

/-- The covariance of two lines, `a` and `b` are one inside the photon and zero outside. -/
def cov : ℝ := (τ + X - X * (a + b) + T * (a * b)) / (2 * det τ T X)

/-- The mean of a line, `ε` is one if it carries the external momentum, otherwise zero; `E` is the
sum of the parameters of these lines and `Y` of those inside the photon. -/
def mean : ℝ := ε - ((τ + X) * E - X * Y + a * (T * Y - X * E)) / det τ T X

/-- The rate in the squared external momentum. -/
def rate : ℝ := E - ((τ + X) * E ^ 2 - 2 * X * E * Y + T * Y ^ 2) / det τ T X

section Slope

variable {τ a b ε a' ε' x : ℝ} {T X E Y : ℝ → ℝ}

theorem det_slope (h1 : HasDerivAt T 1 x) (h2 : HasDerivAt X a x) (ha : a = 0 ∨ a = 1)
    (h0 : det τ (T x) (X x) ≠ 0) : HasDerivAt (fun y => det τ (T y) (X y))
      (det τ (T x) (X x) * (2 * cov τ (T x) (X x) a a)) x := by
  have h := (h1.mul (h2.const_add τ)).sub (h2.pow 2)
  refine h.congr_deriv ?_
  rw [cov]
  field_simp
  rcases ha with rfl | rfl <;> ring

theorem cov_slope (h1 : HasDerivAt T 1 x) (h2 : HasDerivAt X a x) (ha : a = 0 ∨ a = 1)
    (h0 : det τ (T x) (X x) ≠ 0) (b b' : ℝ) : HasDerivAt (fun y => cov τ (T y) (X y) b b')
      (-2 * (cov τ (T x) (X x) b a * cov τ (T x) (X x) a b')) x := by
  have hd := det_slope h1 h2 ha h0
  have h := (((h2.const_add τ).sub (h2.mul_const (b + b'))).add (h1.mul_const (b * b'))).div
    (hd.const_mul 2) (mul_ne_zero two_ne_zero h0)
  refine h.congr_deriv ?_
  simp only [cov, Pi.add_apply, Pi.sub_apply]
  field_simp
  simp only [det]
  rcases ha with rfl | rfl <;> ring

theorem mean_slope (h1 : HasDerivAt T 1 x) (h2 : HasDerivAt X a x) (h3 : HasDerivAt E ε x)
    (h4 : HasDerivAt Y (ε * a) x) (ha : a = 0 ∨ a = 1) (h0 : det τ (T x) (X x) ≠ 0) (b ε' : ℝ) :
    HasDerivAt (fun y => mean τ (T y) (X y) (E y) (Y y) b ε')
      (-2 * (cov τ (T x) (X x) b a * mean τ (T x) (X x) (E x) (Y x) a ε)) x := by
  have hd := det_slope h1 h2 ha h0
  have h := (((((h2.const_add τ).mul h3).sub (h2.mul h4)).add
    (((h1.mul h4).sub (h2.mul h3)).const_mul b)).div hd h0).const_sub ε'
  refine h.congr_deriv ?_
  simp only [cov, mean, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  simp only [det]
  rcases ha with rfl | rfl <;> ring

theorem rate_slope (h1 : HasDerivAt T 1 x) (h2 : HasDerivAt X a x) (h3 : HasDerivAt E ε x)
    (h4 : HasDerivAt Y (ε * a) x) (ha : a = 0 ∨ a = 1) (hε : ε = 0 ∨ ε = 1)
    (h0 : det τ (T x) (X x) ≠ 0) :
    HasDerivAt (fun y => rate τ (T y) (X y) (E y) (Y y))
      (mean τ (T x) (X x) (E x) (Y x) a ε ^ 2) x := by
  have hd := det_slope h1 h2 ha h0
  have h := h3.sub (((((h2.const_add τ).mul (h3.pow 2)).sub
    (((h2.const_mul 2).mul h3).mul h4)).add (h1.mul (h4.pow 2))).div hd h0)
  refine h.congr_deriv ?_
  simp only [cov, mean, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  field_simp
  simp only [det]
  rcases ha with rfl | rfl <;> rcases hε with rfl | rfl <;> simp <;> ring

end Slope

end Two

/-! ### Products of scalar products -/

section Pairs

variable {c : ℝ → Fin 9 → Fin 9 → ℝ} {m : ℝ → Fin 9 → ℝ} {x : ℝ} {j : Fin 9}

/-- **The derivative of the mean of at most two scalar products**: a factor for the determinant, a
factor for the rate, and the product with one more scalar product. -/
theorem pairCoeff_slope (hs : ∀ i k, c x i k = c x k i)
    (hc : ∀ i k, HasDerivAt (fun y => c y i k) (-2 * (c x i j * c x j k)) x)
    (hm : ∀ i, HasDerivAt (fun y => m y i) (-2 * (c x i j * m x j)) x)
    {P : List (Fin 9 × Fin 9)} (hP : P.length ≤ 2) (k : Fin 4) :
    HasDerivAt (fun y => pairCoeff (c y) (m y) P k)
      (4 * c x j j * pairCoeff (c x) (m x) P k +
        m x j ^ 2 * (![0, pairCoeff (c x) (m x) P 0, pairCoeff (c x) (m x) P 1,
          pairCoeff (c x) (m x) P 2] : Fin 4 → ℝ) k -
        pairCoeff (c x) (m x) (P ++ [(j, j)]) k) x := by
  match P with
  | [] =>
    fin_cases k <;> simp [pairCoeff] <;>
      exact (hasDerivAt_const x _).congr_deriv (by ring)
  | [p] =>
    have s2 := hs j p.2
    fin_cases k <;> simp [pairCoeff, linkFree, linkMean]
    · exact ((hc p.1 p.2).const_mul 4).congr_deriv (by rw [s2]; ring)
    · exact ((hm p.1).fun_mul (hm p.2)).congr_deriv (by ring)
    · exact (hasDerivAt_const x _).congr_deriv (by ring)
    · exact (hasDerivAt_const x _).congr_deriv (by ring)
  | [p, q] =>
    have s1 := hs j p.1
    have s2 := hs j p.2
    have s3 := hs j q.1
    have s4 := hs j q.2
    have s5 := hs q.1 p.1
    have s6 := hs q.1 p.2
    have s7 := hs q.2 p.1
    have s8 := hs q.2 p.2
    fin_cases k <;> simp [pairCoeff, linkFree, linkMean, circle, chain]
    · refine HasDerivAt.congr_deriv (HasDerivAt.fun_add
        (((hc p.1 p.2).const_mul 4).fun_mul ((hc q.1 q.2).const_mul 4))
        ((((hc p.1 q.1).fun_mul (hc p.2 q.2)).fun_add
          ((hc p.1 q.2).fun_mul (hc p.2 q.1))).const_mul 4)) ?_
      simp only [s1, s2, s3, s4]
      ring
    · refine HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.fun_add
        (((hc p.1 p.2).const_mul 4).fun_mul ((hm q.1).fun_mul (hm q.2)))
        (((hm p.1).fun_mul (hm p.2)).fun_mul ((hc q.1 q.2).const_mul 4)))
        (HasDerivAt.fun_add (HasDerivAt.fun_add (HasDerivAt.fun_add
          ((hc p.1 q.1).fun_mul ((hm p.2).fun_mul (hm q.2)))
          ((hc p.1 q.2).fun_mul ((hm p.2).fun_mul (hm q.1))))
          ((hc p.2 q.1).fun_mul ((hm p.1).fun_mul (hm q.2))))
          ((hc p.2 q.2).fun_mul ((hm p.1).fun_mul (hm q.1))))) ?_
      simp only [s2, s3, s4, s5, s6, s7, s8]
      ring
    · refine HasDerivAt.congr_deriv (((hm p.1).fun_mul (hm p.2)).fun_mul
        ((hm q.1).fun_mul (hm q.2))) ?_
      ring
    · exact (hasDerivAt_const x _).congr_deriv (by ring)
  | _ :: _ :: _ :: _ => simp at hP

end Pairs

/-- The mean of a product of scalar products depends only on the lines that occur. -/
theorem pairCoeff_on {c c' : Fin 9 → Fin 9 → ℝ} {m m' : Fin 9 → ℝ} {S : Fin 9 → Prop}
    (hc : ∀ i k, S i → S k → c i k = c' i k) (hm : ∀ i, S i → m i = m' i)
    {P : List (Fin 9 × Fin 9)} (hP : ∀ p ∈ P, S p.1 ∧ S p.2) :
    pairCoeff c m P = pairCoeff c' m' P := by
  match P with
  | [] => rfl
  | [p] =>
    obtain ⟨p1, p2⟩ := hP p (by simp)
    simp only [pairCoeff, hc _ _ p1 p2, hm _ p1, hm _ p2]
  | [p, q] =>
    obtain ⟨p1, p2⟩ := hP p (by simp)
    obtain ⟨q1, q2⟩ := hP q (by simp)
    simp only [pairCoeff, linkFree, linkMean, hc _ _ p1 p2, hc _ _ q1 q2, hc _ _ p1 q1,
      hc _ _ p1 q2, hc _ _ p2 q1, hc _ _ p2 q2, hm _ p1, hm _ p2, hm _ q1, hm _ q2]
  | [p, q, r] =>
    obtain ⟨p1, p2⟩ := hP p (by simp)
    obtain ⟨q1, q2⟩ := hP q (by simp)
    obtain ⟨r1, r2⟩ := hP r (by simp)
    simp only [pairCoeff, linkFree, linkMean, circle, chain, hc _ _ p1 p2, hc _ _ q1 q2,
      hc _ _ r1 r2, hc _ _ p1 q1, hc _ _ p1 q2, hc _ _ p2 q1, hc _ _ p2 q2, hc _ _ p1 r1,
      hc _ _ p1 r2, hc _ _ p2 r1, hc _ _ p2 r2, hc _ _ q1 r1, hc _ _ q1 r2, hc _ _ q2 r1,
      hc _ _ q2 r2, hc _ _ r1 p1, hc _ _ r1 p2, hc _ _ r2 p1, hc _ _ r2 p2, hc _ _ q1 p1,
      hc _ _ q1 p2, hc _ _ q2 p1, hc _ _ q2 p2, hc _ _ r1 q1, hc _ _ r1 q2, hc _ _ r2 q1,
      hc _ _ r2 q2, hm _ p1, hm _ p2, hm _ q1, hm _ q2, hm _ r1,
      hm _ r2]
  | _ :: _ :: _ :: _ :: _ => rfl

/-! ### The words with at most one photon -/

variable {n m : ℕ} (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ)

/-- The parameter of the photon, one if there is none. -/
def lightParam : ℝ := if h : 0 < n then t ⟨0, h⟩ else 1

theorem lightParam_pos (ht : ∀ i, 0 < t i) : 0 < lightParam t := by
  unfold lightParam
  split_ifs
  · exact ht _
  · exact one_pos

/-- One for the lines inside the photon, otherwise zero. -/
def inside (i : Fin 9) : ℝ := massRow l i 1

/-- One for the lines that carry the external momentum, otherwise zero. -/
def outer (i : Fin 9) : ℝ := massExt l i

theorem inside_cases (i : Fin 9) : inside l i = 0 ∨ inside l i = 1 := by
  unfold inside massRow lineRow openAt
  split_ifs <;> simp

theorem outer_cases (i : Fin 9) : outer l i = 0 ∨ outer l i = 1 := by
  unfold outer massExt lineExt
  split_ifs <;> simp

/-- The sum of the electron parameters with weights `g`. -/
def lineSum (hm : m ≤ 6) (g : Fin 9 → ℝ) : ℝ :=
  ∑ i, α i * g (Fin.castLE (hm.trans (by norm_num)) i)

theorem sum_param (hn : n ≤ 1) (hm : m ≤ 6) (g : Fin 9 → ℝ) :
    ∑ i, massParam t α i * g i = lineSum α hm g + lightParam t * g 6 + g 7 := by
  unfold lineSum lightParam
  interval_cases n <;> interval_cases m <;>
    simp [Fin.sum_univ_succ, massParam, lineParam] <;> ring_nf

theorem open_one (hn : n ≤ 1) (k : List (Letter n)) : openAt (k.map wide) 1 = 0 := by
  have : (k.map wide).count (.light (1 : Fin 2)) = 0 := by
    refine List.count_eq_zero.mpr fun hj => ?_
    obtain ⟨b, -, hb⟩ := List.mem_map.mp hj
    cases b with
    | light i =>
      have h : (i : ℕ) = 0 := by omega
      simp [wide, h] at hb
    | leg => simp [wide] at hb
    | mass => simp [wide] at hb
  simp [openAt, this]

theorem row_line (hn : n ≤ 1) {i : Fin 9} (hi : (i : ℕ) < 6) :
    ∀ a, (massRow l i a : ℝ) = ![1, inside l i, 0] a := by
  have h : massRow l i = ![1, massRow l i 1, 0] := by
    simp only [massRow, lineRow, hi, ite_true, ← List.map_take, open_one hn]
    rfl
  intro a
  rw [h]
  fin_cases a <;> simp [inside]

theorem row_rest : massRow l 6 = ![0, 1, 0] ∧ massRow l 7 = ![0, 0, 1] ∧ massExt l 6 = 0 ∧
    massExt l 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [massRow, massExt, lineRow, lineExt]

section Sums

variable (hm : m ≤ 6)

/-- The four sums on which a word with at most one photon depends. -/
abbrev sumT : ℝ := lineSum α hm fun _ => 1

@[inherit_doc sumT] abbrev sumX : ℝ := lineSum α hm (inside l)

@[inherit_doc sumT] abbrev sumE : ℝ := lineSum α hm (outer l)

@[inherit_doc sumT] abbrev sumY : ℝ := lineSum α hm fun i => outer l i * inside l i

theorem gMat_two (hn : n ≤ 1) : gMat (massRow l) (massParam t α) =
    !![sumT α hm, sumX l α hm, 0; sumX l α hm, lightParam t + sumX l α hm, 0; 0, 0, 1] := by
  obtain ⟨r6, r7, -, -⟩ := row_rest l
  ext a b
  simp only [gMat, Matrix.of_apply]
  rw [sum_param t α hn hm fun i => (massRow l i a : ℝ) * massRow l i b, r6, r7]
  have h (i : Fin m) : ((Fin.castLE (hm.trans (by norm_num)) i : Fin 9) : ℕ) < 6 :=
    i.2.trans_le hm
  have h2 (x : ℝ) (hx : x = 0 ∨ x = 1) : x * x = x := by rcases hx with rfl | rfl <;> simp
  simp only [lineSum, row_line l hn (h _)]
  fin_cases a <;> fin_cases b <;> simp [h2 _ (inside_cases l _), add_comm]

theorem gVec_two (hn : n ≤ 1) : gVec (massRow l) (massExt l) (massParam t α) =
    ![sumE l α hm, sumY l α hm, 0] := by
  obtain ⟨r6, r7, e6, e7⟩ := row_rest l
  funext a
  simp only [gVec]
  rw [sum_param t α hn hm fun i => (massExt l i : ℝ) * massRow l i a, e6, e7]
  have h (i : Fin m) : ((Fin.castLE (hm.trans (by norm_num)) i : Fin 9) : ℕ) < 6 :=
    i.2.trans_le hm
  simp only [lineSum, row_line l hn (h _), ← outer.eq_def]
  fin_cases a <;> simp

theorem gU_two (hn : n ≤ 1) : gU (massRow l) (massParam t α) =
    Two.det (lightParam t) (sumT α hm) (sumX l α hm) := by
  rw [gU, gMat_two l t α hm hn, Matrix.det_fin_three, Two.det]
  simp
  ring

theorem cov_two (hn : n ≤ 1) {i k : Fin 9} (hi : (i : ℕ) < 6) (hk : (k : ℕ) < 6) :
    cov (massRow l) (massParam t α) i k =
      Two.cov (lightParam t) (sumT α hm) (sumX l α hm) (inside l i) (inside l k) := by
  simp only [Electron.cov, gC, gU_two l t α hm hn, gMat_two l t α hm hn,
    Matrix.adjugate_fin_three, row_line l hn hi, row_line l hn hk, Two.cov, Fin.sum_univ_three]
  simp
  ring

theorem mean_two (hn : n ≤ 1) {i : Fin 9} (hi : (i : ℕ) < 6) :
    mean (massRow l) (massExt l) (massParam t α) i =
      Two.mean (lightParam t) (sumT α hm) (sumX l α hm) (sumE l α hm) (sumY l α hm) (inside l i)
        (outer l i) := by
  simp only [Electron.mean, gS, gU_two l t α hm hn, gMat_two l t α hm hn, gVec_two l t α hm hn,
    Matrix.adjugate_fin_three, row_line l hn hi, Two.mean, Fin.sum_univ_three, Matrix.mulVec,
    dotProduct, ← outer.eq_def]
  simp
  ring

theorem rate_two (hn : n ≤ 1) : massRate l t α =
    Two.rate (lightParam t) (sumT α hm) (sumX l α hm) (sumE l α hm) (sumY l α hm) := by
  obtain ⟨-, -, e6, e7⟩ := row_rest l
  have h2 (x : ℝ) (hx : x = 0 ∨ x = 1) : x ^ 2 = x := by rcases hx with rfl | rfl <;> simp
  have h : ∑ i, massParam t α i * (massExt l i : ℝ) ^ 2 = sumE l α hm := by
    rw [sum_param t α hn hm fun i => (massExt l i : ℝ) ^ 2, e6, e7]
    simp only [lineSum, ← outer.eq_def, h2 _ (outer_cases l _)]
    simp
  rw [massRate, rad, h, gF, gU_two l t α hm hn, gMat_two l t α hm hn, gVec_two l t α hm hn,
    Two.rate]
  simp only [Matrix.adjugate_fin_three, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
  simp
  ring

theorem lineSum_slope (g : Fin 9 → ℝ) (j : Fin m) :
    HasDerivAt (fun x => lineSum (Function.update α j x) hm g)
      (g (Fin.castLE (hm.trans (by norm_num)) j)) (α j) := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin m)), HasDerivAt
      (fun x => Function.update α j x i * g (Fin.castLE (hm.trans (by norm_num)) i))
      (if i = j then g (Fin.castLE (hm.trans (by norm_num)) i) else 0) (α j) := by
    intro i _
    split_ifs with e
    · subst e
      simpa using (hasDerivAt_id (α i)).mul_const (g (Fin.castLE (hm.trans (by norm_num)) i))
    · simp only [Function.update_of_ne e]
      exact hasDerivAt_const _ _
  have h1 := HasDerivAt.fun_sum h
  simpa [lineSum] using h1

/-- The rational functions of the word at the parameters `α`. -/
abbrev covR (i k : Fin 9) : ℝ :=
  Two.cov (lightParam t) (sumT α hm) (sumX l α hm) (inside l i) (inside l k)

@[inherit_doc covR] abbrev meanR (i : Fin 9) : ℝ :=
  Two.mean (lightParam t) (sumT α hm) (sumX l α hm) (sumE l α hm) (sumY l α hm) (inside l i)
    (outer l i)

@[inherit_doc covR] abbrev detR : ℝ := Two.det (lightParam t) (sumT α hm) (sumX l α hm)

/-- The sum over a table with the rational functions. -/
def tableR (T : Pairs) (k : Fin 4) : ℝ :=
  (T.map fun r => (r.1 : ℝ) * pairCoeff (covR l t α hm) (meanR l t α hm) r.2 k).sum

/-- The products in a table have at most `N` factors and only electron lines. -/
def Short (N : ℕ) (T : Pairs) : Prop :=
  ∀ r ∈ T, r.2.length ≤ N ∧ ∀ p ∈ r.2, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6

theorem pairsCoeff_two (hn : n ≤ 1) {T : Pairs} (hT : Short 3 T) (k : Fin 4) :
    pairsCoeff l T t α k = (detR l t α hm)⁻¹ ^ 2 * tableR l t α hm T k := by
  rw [pairsCoeff, tableR]
  simp only [gU_two l t α hm hn]
  congr 2
  refine List.map_congr_left fun r hr => ?_
  rw [pairCoeff_on (S := fun i => (i : ℕ) < 6) (fun i k hi hk => cov_two l t α hm hn hi hk)
    (fun i hi => mean_two l t α hm hn hi) (hT r hr).2]

/-- `loopPart` of a word with at most one photon by the rational functions. -/
theorem loopPart_two (hn : n ≤ 1) {T : Pairs} (hT : Short 3 T) (s : ℝ) : loopPart l T t s α =
    Real.exp (-lineSum α hm fun _ => 1) * expRest (Two.rate (lightParam t) (sumT α hm)
      (sumX l α hm) (sumE l α hm) (sumY l α hm))
        (fun k => (detR l t α hm)⁻¹ ^ 2 * tableR l t α hm T k) s := by
  rw [loopPart, rate_two l t α hm hn,
    show pairsCoeff l T t α = fun k => _ from funext (pairsCoeff_two l t α hm hn hT)]
  simp only [lineSum, mul_one]

theorem cutTable_sum (j : Fin 9) (T : Pairs) (k : Fin 4) : tableR l t α hm (cutTable j T) k =
    -tableR l t α hm T k - (T.map fun r => (r.1 : ℝ) *
      pairCoeff (covR l t α hm) (meanR l t α hm) (r.2 ++ [(j, j)]) k).sum := by
  unfold tableR cutTable
  induction T with
  | nil => simp
  | cons r T ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ih]
    push_cast
    ring

theorem cutTable_short {j : Fin 9} (hj : (j : ℕ) < 6) {N : ℕ} {T : Pairs} (hT : Short N T) :
    Short (N + 1) (cutTable j T) := by
  intro r hr
  obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp hr
  obtain ⟨h1, h2⟩ := hT q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨h1.trans (Nat.le_succ N), h2⟩
  · refine ⟨by simpa using h1, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with h | h
    · exact h2 p h
    · rw [List.mem_singleton.mp h]
      exact ⟨hj, hj⟩

theorem Short.mono {N N' : ℕ} (h : N ≤ N') {T : Pairs} (hT : Short N T) : Short N' T :=
  fun r hr => ⟨(hT r hr).1.trans h, (hT r hr).2⟩

/-! ### The derivative -/

private theorem rest_slope {r : ℝ → ℝ} {c : ℝ → Fin 4 → ℝ} {r' x : ℝ} {c' : Fin 4 → ℝ}
    (hr : HasDerivAt r r' x) (hc : ∀ k, HasDerivAt (fun y => c y k) (c' k) x) (h3 : c x 3 = 0)
    (s : ℝ) : HasDerivAt (fun y => expRest (r y) (c y) s) (expRest (r x)
      (fun k => c' k - r' * (![0, c x 0, c x 1, c x 2] : Fin 4 → ℝ) k) s) x := by
  have h1 : HasDerivAt (fun y => Real.exp (-(s * r y))) (Real.exp (-(s * r x)) * -(s * r')) x :=
    ((hr.const_mul s).neg).exp
  have h := ((((h1.sub_const 1).add (hr.const_mul s)).mul (hc 0)).add
    (((h1.sub_const 1).const_mul s).mul (hc 1))).add
      (h1.mul (((hc 2).const_mul (s ^ 2)).add ((hc 3).const_mul (s ^ 3))))
  refine h.congr_deriv ?_
  simp only [expRest, Pi.add_apply, h3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem tableR_three {T : Pairs} (hT : Short 2 T) : tableR l t α hm T 3 = 0 := by
  unfold tableR
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  have h := (hT r hr).1
  match hP : r.2 with
  | [] => simp [pairCoeff]
  | [p] => simp [pairCoeff]
  | [p, q] => simp [pairCoeff]
  | _ :: _ :: _ :: _ => rw [hP] at h; simp at h

variable {l t α}

/-- **The derivative of `loopPart` in the parameter of the line `j`** is `loopPart` for the table
`cutTable j T`. -/
theorem loopPart_deriv (hn : n ≤ 1) {T : Pairs} (hT : Short 2 T) (j : Fin m)
    (h0 : detR l t α hm ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => loopPart l T t s (Function.update α j x))
      (loopPart l (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T) t s α) (α j) := by
  set J : Fin 9 := Fin.castLE (hm.trans (by norm_num)) j with hJ
  have hj : (J : ℕ) < 6 := j.2.trans_le hm
  have e0 : Function.update α j (α j) = α := Function.update_eq_self j α
  have d1 := lineSum_slope α hm (fun _ => 1) j
  have d2 := lineSum_slope α hm (inside l) j
  have d3 := lineSum_slope α hm (outer l) j
  have d4 := lineSum_slope α hm (fun i => outer l i * inside l i) j
  have h0' : Two.det (lightParam t) (sumT (Function.update α j (α j)) hm)
      (sumX l (Function.update α j (α j)) hm) ≠ 0 := by rwa [e0]
  have a := inside_cases l J
  have hD := Two.det_slope d1 d2 a h0'
  have hR := Two.rate_slope d1 d2 d3 d4 a (outer_cases l J) h0'
  have hc (i k : Fin 9) := Two.cov_slope d1 d2 a h0' (inside l i) (inside l k)
  have hm' (i : Fin 9) := Two.mean_slope d1 d2 d3 d4 a h0' (inside l i) (outer l i)
  have hsum (k : Fin 4) : HasDerivAt (fun x => tableR l t (Function.update α j x) hm T k)
      (4 * covR l t α hm J J * tableR l t α hm T k + meanR l t α hm J ^ 2 *
        (![0, tableR l t α hm T 0, tableR l t α hm T 1, tableR l t α hm T 2] : Fin 4 → ℝ) k -
        (T.map fun r => (r.1 : ℝ) *
          pairCoeff (covR l t α hm) (meanR l t α hm) (r.2 ++ [(J, J)]) k).sum) (α j) := by
    unfold tableR
    clear h0
    induction T with
    | nil =>
      refine (hasDerivAt_const (α j) (0 : ℝ)).congr_deriv ?_
      fin_cases k <;> simp
    | cons r T ih =>
      have h1 := pairCoeff_slope (c := fun x => covR l t (Function.update α j x) hm)
        (m := fun x => meanR l t (Function.update α j x) hm) (j := J) (x := α j)
        (fun i k => by simp only [covR, Two.cov]; ring) hc hm' (hT r List.mem_cons_self).1 k
      have h2 := (h1.const_mul (r.1 : ℝ)).add (ih fun q hq => hT q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons]
      refine h2.congr_deriv ?_
      simp only [e0]
      fin_cases k <;> simp <;> ring
  have hq (k : Fin 4) := ((hD.fun_inv h0').fun_pow 2).fun_mul (hsum k)
  have hE : HasDerivAt (fun x => Real.exp (-lineSum (Function.update α j x) hm fun _ => 1))
      (Real.exp (-lineSum α hm fun _ => 1) * -1) (α j) := by
    have h := d1.fun_neg.exp
    rwa [e0] at h
  have key := hE.fun_mul (rest_slope hR hq (by simp only [e0, tableR_three l t α hm hT, mul_zero])
    s)
  simp only [loopPart_two l t _ hm hn (hT.mono (by norm_num)),
    loopPart_two l t _ hm hn (cutTable_short hj hT), cutTable_sum]
  refine key.congr_deriv ?_
  rw [detR] at h0
  simp only [e0, expRest, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, detR, covR,
    meanR, ← hJ]
  generalize Real.exp (-(s * Two.rate (lightParam t) (sumT α hm) (sumX l α hm) (sumE l α hm)
    (sumY l α hm))) = W
  generalize Two.rate (lightParam t) (sumT α hm) (sumX l α hm) (sumE l α hm) (sumY l α hm) = R
  generalize Two.det (lightParam t) (sumT α hm) (sumX l α hm) = D at h0 ⊢
  push_cast
  field_simp
  ring

end Sums

end

end QED.FourLoop.QuenchedLoop.Electron
end
