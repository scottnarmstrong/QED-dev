/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopD.BoxLink
public import QED.FourLoop.LoopD.LineSplit

/-!
# Group IV(d): the words of the open line as matrices

At the momenta `k = -z` the words of the open line, for fixed values of the indices, are traces of
the open line of the integrand.

* `partM`: the matrix of a part of the line divided by its lines, `termV_open`: the open line;
* `lineP_eq`, `lineS_eq`, `lineM_eq`: the line with one insertion along the external momentum,
  without insertion, and with two spatial insertions;
* `lineProj_eq`: the projection of the integrand, up to its charge part, is the combination of the
  words;
* `odd_eq`: the odd products.
-/

public section

open Complex Matrix
open QED.DimReg.FormalTrace
open QED.TotalProof.Lbl
open QED.FourLoop.LoopC (Mom Term ix sl el sqAt vecAt wordMat dotC wordMat_append vecAt_ext)
open QED.FourLoop.InnerLight

namespace QED.FourLoop.LoopD

variable {m : Fin 5 → Fin 4 → ℂ} {z : Fin 3 → Fin 4 → ℂ}

/-! ### Insertions -/

/-- The open line with the insertion `A`, summed over the three lines. -/
@[expose] noncomputable def insOne (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (A : Spin) : Spin :=
  ∑ j, lineWord ν (Function.update S j (S j * A * S j))

/-- The open line with two insertions, `A` to the left of `B`. -/
@[expose] noncomputable def insTwo (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (A B : Spin) : Spin :=
  ∑ j, lineWord ν (Function.update S j (S j * A * S j * B * S j)) +
    ∑ i, ∑ j ∈ Finset.Ioi i, lineWord ν
      (Function.update (Function.update S i (S i * A * S i)) j (S j * B * S j))

private theorem ioi : Finset.Ioi (0 : Fin 3) = {1, 2} ∧ Finset.Ioi (1 : Fin 3) = {2} ∧
    Finset.Ioi (2 : Fin 3) = ∅ := by decide

theorem insOne_smul (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (c : ℂ) (A : Spin) :
    insOne S ν (c • A) = c • insOne S ν A := by
  simp [insOne, Fin.sum_univ_three, lineWord, Function.update_apply, smul_add]

theorem insTwo_smul (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (c : ℂ) (A : Spin) :
    insTwo S ν (c • A) (c • A) = (c * c) • insTwo S ν A A := by
  simp [insTwo, Fin.sum_univ_three, ioi, lineWord, Function.update_apply, smul_add, smul_smul]

theorem insTwo_left (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (c : ℂ) (A B : Spin) :
    insTwo S ν (c • A) B = c • insTwo S ν A B := by
  simp [insTwo, Fin.sum_univ_three, ioi, lineWord, Function.update_apply, smul_add]

theorem insTwo_right (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) (c : ℂ) (A B : Spin) :
    insTwo S ν A (c • B) = c • insTwo S ν A B := by
  simp [insTwo, Fin.sum_univ_three, ioi, lineWord, Function.update_apply, smul_add]

/-! ### The parts of the line -/

/-- The matrix of a part of the line, divided by its lines. -/
@[expose] noncomputable def partM (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) (t : Term) :
    Spin := (t.coef * (t.den.map fun n => (lineD F m n)⁻¹).prod) • wordMat 1 m i t.word

/-- **The open line** as a trace. -/
theorem termV_open (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) (front : List (Factor Mom))
    (S : Fin 3 → Term) : termV F m i (openTerm front S) =
      trace (wordMat 1 m i front * lineWord (fun j => i j) fun j => partM F m i (S j)) := by
  have f : List.finRange 3 = [0, 1, 2] := by decide
  have e (n : ℕ) : wordMat 1 m i [ix n] = gammaE (i n) := by
    simp [wordMat, factorMat, letterMat, ix]
  have e0 : ([] : List (Factor Mom)) = [] := rfl
  simp only [termV, openTerm, join, f, List.foldr_cons, List.foldr_nil, wordMat_append, e, partM,
    lineWord, List.nil_append, List.append_nil, List.map_append, List.prod_append]
  simp only [smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, mul_assoc]
  push_cast
  simp
  ring

/-- The product of two terms. -/
theorem termV_scale (F : Fin 3) (m : Fin 5 → Fin 4 → ℂ) (i : ℕ → Fin 4) (n : ℤ) (t : Term) :
    termV F m i (join ⟨n, [], []⟩ t) = n * termV F m i t := by
  simp only [termV, join, List.nil_append, Int.cast_mul]
  ring

/-- The propagator at external momentum zero. -/
@[expose] noncomputable def rest (z : Fin 4 → ℂ) : Spin := (sqC z + 1)⁻¹ • numE 1 (-z)

private theorem vec_k (hz : ∀ j : Fin 3, m j.castSucc.castSucc = -z j) (j : Fin 3) :
    vecAt m (k j) = -z j := by
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  funext μ
  fin_cases j
  · simpa [vecAt, k, Fin.sum_univ_five] using congrFun h0 μ
  · simpa [vecAt, k, Fin.sum_univ_five] using congrFun h1 μ
  · simpa [vecAt, k, Fin.sum_univ_five] using congrFun h2 μ

private theorem vec_e (h4 : m 4 = restE 1) (hz : ∀ j : Fin 3, m j.castSucc.castSucc = -z j)
    (j : Fin 3) : vecAt m (LoopC.ext + k j) = restE 1 - z j := by
  rw [LoopC.vecAt_add, vecAt_ext, h4, vec_k hz, sub_eq_add_neg]

theorem mat_pp (h4 : m 4 = restE 1) (i : ℕ → Fin 4) :
    factorMat gammaE 1 (vecAt m) i pp = slashE (restE 1) := by
  change ∑ μ, vecAt m LoopC.ext μ • gammaE μ = _
  rw [vecAt_ext, h4, slashE]

private theorem mat_front (h4 : m 4 = restE 1) (i : ℕ → Fin 4) :
    factorMat gammaE 1 (vecAt m) i (.prop LoopC.ext) = numE 1 (restE 1) := by
  rw [factorMat, vecAt_ext, h4, numE, slashE, ofReal_one]

private theorem mat_el (h4 : m 4 = restE 1) (hz : ∀ j : Fin 3, m j.castSucc.castSucc = -z j)
    (i : ℕ → Fin 4) (j : Fin 3) :
    factorMat gammaE 1 (vecAt m) i (el (k j)) = numE 1 (restE 1 - z j) := by
  rw [el, factorMat, vec_e h4 hz, numE, slashE, ofReal_one]

private theorem mat_o (hz : ∀ j : Fin 3, m j.castSucc.castSucc = -z j)
    (i : ℕ → Fin 4) (j : Fin 3) :
    factorMat gammaE 1 (vecAt m) i (.prop (k j)) = numE 1 (-z j) := by
  rw [factorMat, vec_k hz, numE, slashE, ofReal_one]

/-- The denominators of the electron lines. -/
theorem lineD_electron (h4 : m 4 = restE 1) (hz : ∀ j : Fin 3, m j.castSucc.castSucc = -z j)
    (F j : Fin 3) : lineD F m (4 + j.val) = sqC (z j) + 2 * I * z j 0 := by
  have h : rowU F (4 + j.val) = LoopC.ext + k j := by fin_cases j <;> rfl
  rw [lineD, h, sqAt, vec_e h4 hz, ite_eq_right (by omega)]
  simp only [dotC, sqC, restE, Fin.sum_univ_four, Pi.sub_apply, cons_val_zero, cons_val_one,
    cons_val]
  push_cast
  linear_combination I_sq

/-- The denominators of the lines at external momentum zero. -/
theorem lineD_rest (hz : ∀ j : Fin 3, m j.castSucc.castSucc = -z j) (F j : Fin 3) :
    lineD F m (11 + j.val) = sqC (z j) + 1 := by
  have h : rowU F (11 + j.val) = k j := by fin_cases j <;> rfl
  rw [lineD, h, sqAt, vec_k hz, ite_eq_right (by omega)]
  simp [dotC, sqC, sq]

variable (h4 : m 4 = restE 1) (hz : ∀ j : Fin 3, m j.castSucc.castSucc = -z j) (F : Fin 3)
  (i : ℕ → Fin 4)
include h4 hz

theorem partM_plain (j : Fin 3) : partM F m i (plain j) = electron (z j) := by
  simp only [partM, plain, wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mat_el h4 hz, lineD_electron h4 hz, electron, mul_one, Int.cast_one, one_mul]

theorem partM_one (j : Fin 3) (y : Factor Mom) : partM F m i (insert₁ j y) =
    electron (z j) * factorMat gammaE 1 (vecAt m) i y * electron (z j) := by
  simp only [partM, insert₁, wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mat_el h4 hz, lineD_electron h4 hz, electron, mul_one, Int.cast_one, one_mul, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc]

theorem partM_two (j : Fin 3) (y y' : Factor Mom) : partM F m i (insert₂ j y y') =
    electron (z j) * factorMat gammaE 1 (vecAt m) i y * electron (z j) *
      factorMat gammaE 1 (vecAt m) i y' * electron (z j) := by
  simp only [partM, insert₂, wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mat_el h4 hz, lineD_electron h4 hz, electron, mul_one, Int.cast_one, one_mul, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_assoc]

omit h4 in
theorem partM_rest (j : Fin 3) : partM F m i (part j 0) = rest (z j) := by
  simp only [partM, part, cons_val_zero, wordMat, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mat_o hz, lineD_rest hz, rest, mul_one, Int.cast_one, one_mul]

theorem partM_unit (j : Fin 3) : partM F m i (part j 1) =
    -(rest (z j) * slashE (restE 1) * rest (z j)) := by
  have e : part j 1 = ⟨-1, [.prop (k j), pp, .prop (k j)], [11 + j.val, 11 + j.val]⟩ := rfl
  simp only [partM, e, wordMat, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mat_o hz, mat_pp h4, lineD_rest hz, rest, mul_one, Int.cast_one, Int.cast_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, neg_smul, one_mul]

omit h4 hz in
private theorem partM_update (S : Fin 3 → Term) (j : Fin 3) (t : Term) :
    (fun a => partM F m i (Function.update S j t a)) =
      Function.update (fun a => partM F m i (S a)) j (partM F m i t) := by
  funext a
  simp only [Function.update_apply]
  split_ifs <;> rfl

/-! ### The words with at most one insertion -/

/-- **One insertion along the external momentum.** -/
theorem lineP_eq : (lineP.map (termV F m i)).sum = trace (numE 1 (restE 1) *
    insOne (fun j => electron (z j)) (fun j => i j) (slashE (restE 1))) := by
  have f : List.finRange 3 = [0, 1, 2] := by decide
  have w : wordMat 1 m i [.prop LoopC.ext] = numE 1 (restE 1) := by
    simp only [wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mat_front h4]
  simp only [lineP, f, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termV_open,
    partM_update, partM_one h4 hz, partM_plain h4 hz, w, mat_pp h4, insOne,
    Fin.sum_univ_three, mul_add, trace_add, add_zero, add_assoc]

/-- **No insertion.** -/
theorem lineS_eq : termV F m i lineS =
    trace (slashE (restE 1) * lineWord (fun j => i j) fun j => electron (z j)) := by
  have w : wordMat 1 m i [pp] = slashE (restE 1) := by
    simp only [wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mat_pp h4]
  simp only [lineS, termV_open, partM_plain h4 hz, w]

/-- **The odd products.** -/
theorem odd_eq : (oddTerms.map (termV F m i)).sum =
    -trace (slashE (restE 1) * lineWord (fun j => i j) fun j => rest (z j)) +
      trace (insOne (fun j => rest (z j)) (fun j => i j) (slashE (restE 1))) := by
  have w : wordMat 1 m i [pp] = slashE (restE 1) := by
    simp only [wordMat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mat_pp h4]
  have w0 : wordMat 1 m i [] = 1 := rfl
  have c (c : Fin 3 → Fin 4) (n : Fin 3) (hc : ∀ j, c j = if j = n then 1 else 0) :
      (fun j => partM F m i (part j (c j))) = Function.update (fun j => rest (z j)) n
        (-(rest (z n) * slashE (restE 1) * rest (z n))) := by
    funext j
    rw [hc, Function.update_apply]
    split_ifs with h
    · rw [h, partM_unit h4 hz]
    · rw [partM_rest hz]
  simp only [oddTerms, unitChoices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termV_scale, termV_open, partM_rest hz, w, w0, one_mul,
    c ![1, 0, 0] 0 (by decide), c ![0, 1, 0] 1 (by decide), c ![0, 0, 1] 2 (by decide)]
  simp [insOne, Fin.sum_univ_three, lineWord, Function.update_apply, trace_add]
  ring

/-! ### Two insertions -/

/-- **Two insertions** `y`, `y'` with fixed values of the indices. -/
theorem pairPlain_sum (front : List (Factor Mom)) (y y' : Factor Mom) :
    ((pairPlain front y y').map (termV F m i)).sum = trace (wordMat 1 m i front *
      insTwo (fun j => electron (z j)) (fun j => i j) (factorMat gammaE 1 (vecAt m) i y)
        (factorMat gammaE 1 (vecAt m) i y')) := by
  have f : List.finRange 3 = [0, 1, 2] := by decide
  have g0 : ([0, 1, 2] : List (Fin 3)).filter (0 ≤ ·) = [0, 1, 2] := by decide
  have g1 : ([0, 1, 2] : List (Fin 3)).filter (1 ≤ ·) = [1, 2] := by decide
  have g2 : ([0, 1, 2] : List (Fin 3)).filter (2 ≤ ·) = [2] := by decide
  have n1 : (1 : Fin 3) ≠ 2 := by decide
  have n2 : (0 : Fin 3) ≠ 2 := by decide
  simp only [pairPlain, f, List.flatMap_cons, List.flatMap_nil, g0, g1, g2, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, ite_true,
    zero_ne_one, n1, n2, ite_false, List.append_nil, termV_open,
    partM_update, partM_one h4 hz, partM_two h4 hz, partM_plain h4 hz, insTwo,
    Fin.sum_univ_three, ioi, mul_add, trace_add, add_zero]
  simp [Finset.sum_pair n1, mul_add, trace_add]
  ring

omit h4 hz in
/-- A scalar moved out of the trace. -/
private theorem trace_two (N : Spin) (S : Fin 3 → Spin) (ν : Fin 4 → Fin 4) :
    let f (A B : Spin) : ℂ := trace (N * A * B * insTwo S ν A B)
    let g (A B : Spin) : ℂ := trace (N * insTwo S ν A B)
    let p : Spin := slashE (restE 1)
    (∑ u, ∑ w, f (gammaE u) (gammaE w)) + ∑ u, f (gammaE u) p + (∑ w, f p (gammaE w)) + f p p +
        (∑ u, g (gammaE u) (gammaE u) + g p p) =
      ∑ k : Fin 3, ∑ l ∈ Finset.univ.erase k, f (gammaE k.succ) (gammaE l.succ) := by
  intro f g p
  have hp : p = (-I) • gammaE 0 := by
    simp [p, slashE, restE, Fin.sum_univ_four]
  have f1 (A : Spin) : f A p = -f A (gammaE 0) := by
    simp only [f, hp, insTwo_right, mul_smul_comm, smul_mul_assoc, trace_smul, smul_smul]
    simp
  have f2 (A : Spin) : f p A = -f (gammaE 0) A := by
    simp only [f, hp, insTwo_left, mul_smul_comm, smul_mul_assoc, trace_smul, smul_smul]
    simp
  have g1 : g p p = -g (gammaE 0) (gammaE 0) := by
    simp only [g, hp, insTwo_smul, mul_smul_comm, trace_smul]
    simp
  have f3 (μ : Fin 4) : f (gammaE μ) (gammaE μ) = -g (gammaE μ) (gammaE μ) := by
    have h : gammaE μ * gammaE μ = -1 := by
      have h := LoopC.gammaE_rule μ μ
      rw [ite_eq_left rfl, ← two_smul ℂ] at h
      refine smul_right_injective Spin (two_ne_zero (α := ℂ)) (h.trans ?_)
      change (-2 : Spin) = (2 : ℂ) • (-1 : Spin)
      rw [smul_neg, two_smul, one_add_one_eq_two]
    simp only [f, g, mul_assoc N, h, mul_neg, neg_mul, one_mul, trace_neg]
  have e (k : Fin 3) : ∑ l ∈ Finset.univ.erase k, f (gammaE k.succ) (gammaE l.succ) =
      ∑ l : Fin 3, f (gammaE k.succ) (gammaE l.succ) - f (gammaE k.succ) (gammaE k.succ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    ring
  simp only [f1, f2, g1, e, f3, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  simp only [Fin.sum_univ_succ (n := 3), Finset.sum_add_distrib]
  linear_combination -(f3 0)

omit h4 hz in
/-- **The projection of the integrand** without its charge part. -/
theorem lineProj_eq (ν : Fin 4 → Fin 4) :
    let S := fun j => electron (z j)
    let p : Spin := slashE (restE 1)
    let f (A B : Spin) : ℂ := trace (numE 1 (restE 1) * A * B * insTwo S ν A B)
    let g (A B : Spin) : ℂ := trace (numE 1 (restE 1) * insTwo S ν A B)
    lineProj z ν = 1 / 4 * trace (numE 1 (restE 1) * insOne S ν p) -
      1 / 12 * ∑ j : Fin 3, trace (gammaE j.succ * lineOne S ν j.succ) - 1 / 12 *
        ((∑ u, ∑ w, f (gammaE u) (gammaE w)) + ∑ u, f (gammaE u) p + (∑ w, f p (gammaE w)) +
          f p p + (∑ u, g (gammaE u) (gammaE u) + g p p)) := by
  intro S p f g
  have hL : numE 1 (restE 1) = 1 + Dirac.gamma 0 := by
    simp [numE, slashE, restE, Fin.sum_univ_four, gammaE, smul_smul]
  have hp : p = (-I) • gammaE 0 := by
    simp [p, slashE, restE, Fin.sum_univ_four]
  have h := trace_two (numE 1 (restE 1)) S ν
  rw [show (∑ u, ∑ w, f (gammaE u) (gammaE w)) + ∑ u, f (gammaE u) p +
    (∑ w, f p (gammaE w)) + f p p + (∑ u, g (gammaE u) (gammaE u) + g p p) = _ from h, hp,
    insOne_smul, mul_smul_comm, trace_smul, smul_eq_mul, hL]
  change trace ((1 + Dirac.gamma 0) * insOne S ν (gammaE 0)) * (-I / 4) - _ - _ = _
  have e : (1 / 4 : ℂ) * (-I * trace ((1 + Dirac.gamma 0) * insOne S ν (gammaE 0))) =
    trace ((1 + Dirac.gamma 0) * insOne S ν (gammaE 0)) * (-I / 4) := by ring
  rw [e]
  rfl

end QED.FourLoop.LoopD

end
