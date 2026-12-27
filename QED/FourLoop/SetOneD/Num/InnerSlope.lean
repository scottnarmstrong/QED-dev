/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerLineBound
public import QED.FourLoop.SetOneD.Num.InnerForm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The derivative of a loop in the parameter of a line in the dimension `d`

The rational functions of a word with at most one photon and their derivatives are those of
`QED.FourLoop.SetOneD.InnerLineSlope`; they do not depend on the dimension. The derivative of the
power `-d / 2` of the determinant cancels against the contraction of the momentum of the line, which
gives `d`. So `loopPart_deriv` has the same form as for `d = 4`: the derivative of `loopPart` for
the table `T` is `loopPart` for the table `cutTable j T`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.SetEGauss QED.WickModel
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron

noncomputable section

/-! ### Products of scalar products -/

section Pairs

variable (d : ℝ) {c : ℝ → Fin 9 → Fin 9 → ℝ} {m : ℝ → Fin 9 → ℝ} {x : ℝ} {j : Fin 9}

/-- **The derivative of the mean of at most two scalar products**: a factor for the determinant, a
factor for the rate, and the product with one more scalar product. -/
theorem pairCoeff_slope (hs : ∀ i k, c x i k = c x k i)
    (hc : ∀ i k, HasDerivAt (fun y => c y i k) (-2 * (c x i j * c x j k)) x)
    (hm : ∀ i, HasDerivAt (fun y => m y i) (-2 * (c x i j * m x j)) x)
    {P : List (Fin 9 × Fin 9)} (hP : P.length ≤ 2) (k : Fin 4) :
    HasDerivAt (fun y => pairCoeff d (c y) (m y) P k)
      (d * c x j j * pairCoeff d (c x) (m x) P k +
        m x j ^ 2 * (![0, pairCoeff d (c x) (m x) P 0, pairCoeff d (c x) (m x) P 1,
          pairCoeff d (c x) (m x) P 2] : Fin 4 → ℝ) k -
        pairCoeff d (c x) (m x) (P ++ [(j, j)]) k) x := by
  match P with
  | [] =>
    fin_cases k <;> simp [pairCoeff] <;>
      exact (hasDerivAt_const x _).congr_deriv (by ring)
  | [p] =>
    have s2 := hs j p.2
    fin_cases k <;> simp [pairCoeff, linkFree, linkMean]
    · exact ((hc p.1 p.2).const_mul d).congr_deriv (by rw [s2]; ring)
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
        (((hc p.1 p.2).const_mul d).fun_mul ((hc q.1 q.2).const_mul d))
        ((((hc p.1 q.1).fun_mul (hc p.2 q.2)).fun_add
          ((hc p.1 q.2).fun_mul (hc p.2 q.1))).const_mul d)) ?_
      simp only [s1, s2, s3, s4]
      ring
    · refine HasDerivAt.congr_deriv (HasDerivAt.fun_add (HasDerivAt.fun_add
        (((hc p.1 p.2).const_mul d).fun_mul ((hm q.1).fun_mul (hm q.2)))
        (((hm p.1).fun_mul (hm p.2)).fun_mul ((hc q.1 q.2).const_mul d)))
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
theorem pairCoeff_on (d : ℝ) {c c' : Fin 9 → Fin 9 → ℝ} {m m' : Fin 9 → ℝ} {S : Fin 9 → Prop}
    (hc : ∀ i k, S i → S k → c i k = c' i k) (hm : ∀ i, S i → m i = m' i)
    {P : List (Fin 9 × Fin 9)} (hP : ∀ p ∈ P, S p.1 ∧ S p.2) :
    pairCoeff d c m P = pairCoeff d c' m' P := by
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

section Sums

variable {n m : ℕ} (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) (hm : m ≤ 6)

/-- The sum over a table with the rational functions. -/
def tableR (d : ℝ) {n m : ℕ} (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) (hm : m ≤ 6)
    (T : Pairs) (k : Fin 4) : ℝ :=
  (T.map fun r => polyAt r.1 d * pairCoeff d (covR l t α hm) (meanR l t α hm) r.2 k).sum

/-- The products in a table have at most `N` factors and only electron lines. -/
def Short (N : ℕ) (T : Pairs) : Prop :=
  ∀ r ∈ T, r.2.length ≤ N ∧ ∀ p ∈ r.2, (p.1 : ℕ) < 6 ∧ (p.2 : ℕ) < 6

theorem pairsCoeff_two (d : ℝ) (hn : n ≤ 1) {T : Pairs} (hT : Short 3 T) (k : Fin 4) :
    pairsCoeff d l T t α k = detR l t α hm ^ (-d / 2) * tableR d l t α hm T k := by
  rw [pairsCoeff, tableR]
  simp only [gU_two l t α hm hn]
  congr 2
  refine List.map_congr_left fun r hr => ?_
  rw [pairCoeff_on d (S := fun i => (i : ℕ) < 6) (fun i k hi hk => cov_two l t α hm hn hi hk)
    (fun i hi => mean_two l t α hm hn hi) (hT r hr).2]

/-- `loopPart` of a word with at most one photon by the rational functions. -/
theorem loopPart_two (d : ℝ) (hn : n ≤ 1) {T : Pairs} (hT : Short 3 T) (s : ℝ) : loopPart d l T t s
    α =
    Real.exp (-lineSum α hm fun _ => 1) * expRest (Two.rate (lightParam t) (sumT α hm)
      (sumX l α hm) (sumE l α hm) (sumY l α hm))
        (fun k => detR l t α hm ^ (-d / 2) * tableR d l t α hm T k) s := by
  rw [loopPart, rate_two l t α hm hn,
    show pairsCoeff d l T t α = fun k => _ from funext (pairsCoeff_two l t α hm d hn hT)]
  simp only [lineSum, mul_one]

theorem polyAt_neg (d : ℝ) : ∀ c : List ℤ, polyAt (c.map (- ·)) d = -polyAt c d
  | [] => by simp [polyAt]
  | a :: c => by
    rw [List.map_cons, polyAt, polyAt, polyAt_neg d c]
    push_cast
    ring

theorem cutTable_sum (d : ℝ) (j : Fin 9) (T : Pairs) (k : Fin 4) : tableR d l t α hm (cutTable j T)
    k =
    -tableR d l t α hm T k - (T.map fun r => polyAt r.1 d *
      pairCoeff d (covR l t α hm) (meanR l t α hm) (r.2 ++ [(j, j)]) k).sum := by
  unfold tableR cutTable
  induction T with
  | nil => simp
  | cons r T ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ih, polyAt_neg]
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

theorem tableR_three (d : ℝ) {T : Pairs} (hT : Short 2 T) : tableR d l t α hm T 3 = 0 := by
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
theorem loopPart_deriv (d : ℝ) (hn : n ≤ 1) {T : Pairs} (hT : Short 2 T) (j : Fin m)
    (h0 : detR l t α hm ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => loopPart d l T t s (Function.update α j x))
      (loopPart d l (cutTable (Fin.castLE (hm.trans (by norm_num)) j) T) t s α) (α j) := by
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
  have hsum (k : Fin 4) : HasDerivAt (fun x => tableR d l t (Function.update α j x) hm T k)
      (d * covR l t α hm J J * tableR d l t α hm T k + meanR l t α hm J ^ 2 *
        (![0, tableR d l t α hm T 0, tableR d l t α hm T 1, tableR d l t α hm T 2] : Fin 4 → ℝ) k -
        (T.map fun r => polyAt r.1 d *
          pairCoeff d (covR l t α hm) (meanR l t α hm) (r.2 ++ [(J, J)]) k).sum) (α j) := by
    unfold tableR
    clear h0
    induction T with
    | nil =>
      refine (hasDerivAt_const (α j) (0 : ℝ)).congr_deriv ?_
      fin_cases k <;> simp
    | cons r T ih =>
      have h1 := pairCoeff_slope d (c := fun x => covR l t (Function.update α j x) hm)
        (m := fun x => meanR l t (Function.update α j x) hm) (j := J) (x := α j)
        (fun i k => by simp only [covR, Two.cov]; ring) hc hm' (hT r List.mem_cons_self).1 k
      have h2 := (h1.const_mul (polyAt r.1 d)).add (ih fun q hq => hT q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.sum_cons]
      refine h2.congr_deriv ?_
      simp only [e0]
      fin_cases k <;> simp <;> ring
  have hq (k : Fin 4) := (hD.rpow_const (p := -d / 2) (.inl h0')).fun_mul (hsum k)
  have hE : HasDerivAt (fun x => Real.exp (-lineSum (Function.update α j x) hm fun _ => 1))
      (Real.exp (-lineSum α hm fun _ => 1) * -1) (α j) := by
    have h := d1.fun_neg.exp
    rwa [e0] at h
  have key := hE.fun_mul (rest_slope hR hq (by simp only [e0, tableR_three l t α hm d hT, mul_zero])
    s)
  simp only [loopPart_two l t _ hm d hn (hT.mono (by norm_num)),
    loopPart_two l t _ hm d hn (cutTable_short hj hT), cutTable_sum]
  refine key.congr_deriv ?_
  rw [detR] at h0
  simp only [e0, Real.rpow_sub_one h0, expRest, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, detR, covR, meanR, ← hJ]
  generalize Real.exp (-(s * Two.rate (lightParam t) (sumT α hm) (sumX l α hm) (sumE l α hm)
    (sumY l α hm))) = W
  generalize Two.rate (lightParam t) (sumT α hm) (sumX l α hm) (sumE l α hm) (sumY l α hm) = R
  generalize Two.det (lightParam t) (sumT α hm) (sumX l α hm) = D at h0 ⊢
  generalize D ^ (-d / 2) = G
  field_simp
  ring

end Sums

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
