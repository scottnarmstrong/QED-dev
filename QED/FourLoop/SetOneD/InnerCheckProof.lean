/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerCheck
public import QED.FourLoop.SetOneD.ElectronLinkProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A subtraction term of a table is a sum of weights times loops if the check succeeds

`termForm_of_check` is the soundness of the checks `frameOK`, `atomsOK`, `loopsOK` and `numOK` of
`QED.FourLoop.SetOneD.InnerCheck`.
-/

@[expose] public section

open QED.ThreeLoopE QED.ThreeLoopE.ThmR QED.WickModel QED.OrderNine
open QED.ThreeLoopE.SetEGauss

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

open Sparse

/-! ### A word with any lines -/

section Word

variable (l : List (Letter 2)) {V : Fin 9 → Sparse} {x : ℕ → ℝ} {β : Fin 9 → ℝ}
  (hβ : ∀ i, val x (V i) = β i)

include hβ

theorem val_matV (a b : Fin 3) : val x (matV l V a b) = gMat (lineRow l) β a b := by
  rw [matV, val_fin, gMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_scale, hβ]
  push_cast
  simp only [List.map_nil, List.prod_nil]
  ring

theorem val_vecV (a : Fin 3) : val x (vecV l V a) = gVec (lineRow l) (lineExt l) β a := by
  rw [vecV, val_fin, gVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_scale, hβ]
  push_cast
  simp only [List.map_nil, List.prod_nil]
  ring

theorem val_adjV (a b : Fin 3) : val x (adjV l V a b) = (gMat (lineRow l) β).adjugate a b := by
  rw [Matrix.adjugate_fin_three]
  fin_cases a <;> fin_cases b <;> simp [adjV, val_cross, val_matV l hβ] <;> ring

theorem val_detV : val x (detV l V) = gU (lineRow l) β := by
  rw [detV, val_fin, gU, Matrix.det_eq_sum_mul_adjugate_row _ 0]
  exact Finset.sum_congr rfl fun b _ => by rw [val_mul, val_matV l hβ, val_adjV l hβ]

theorem val_covV (hU : gU (lineRow l) β ≠ 0) (i j : Fin 9) :
    val x (covV l V i j) = 2 * cov (lineRow l) β i j * gU (lineRow l) β := by
  simp only [covV, val_fin, val_scale, val_adjV l hβ, cov, gC, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  push_cast
  simp only [List.map_nil, List.prod_nil]
  field_simp

theorem val_solV (a : Fin 3) : val x (solV l V a) =
    (gMat (lineRow l) β).adjugate.mulVec (gVec (lineRow l) (lineExt l) β) a := by
  simp only [solV, val_fin, val_mul, val_adjV l hβ, val_vecV l hβ, Matrix.mulVec, dotProduct]

theorem val_meanV (hU : gU (lineRow l) β ≠ 0) (i : Fin 9) :
    val x (meanV l V i) = mean (lineRow l) (lineExt l) β i * gU (lineRow l) β := by
  simp only [meanV, val_append, val_fin, val_scale, val_detV l hβ, val_solV l hβ, mean, gS, sub_mul,
    Finset.sum_mul, List.map_nil, List.prod_nil]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    field_simp

theorem val_radV (hU : gU (lineRow l) β ≠ 0) :
    val x (radV l V) = rad (lineRow l) (lineExt l) β * gU (lineRow l) β := by
  simp only [radV, val_append, val_mul, val_fin, val_scale, hβ, val_vecV l hβ, val_solV l hβ,
    val_detV l hβ, rad, gF, dotProduct, List.map_nil, List.prod_nil]
  have h : ∑ i, ((lineExt l i ^ 2 : ℤ) : ℝ) * 1 * β i = ∑ i, β i * (lineExt l i : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      push_cast
      ring
  rw [h, sub_mul, div_mul_cancel₀ _ hU]
  push_cast
  ring

end Word

/-! ### Polynomials -/

theorem val_powS (x : ℕ → ℝ) (p : Sparse) : ∀ n, val x (powS p n) = val x p ^ n
  | 0 => by simp [powS, val_cons]
  | n + 1 => by rw [powS, val_mul, val_powS x p n, pow_succ, mul_comm]

theorem val_prodS {A : Type} (x : ℕ → ℝ) (f : A → Sparse) : ∀ v : List A,
    val x (prodS f v) = (v.map fun i => val x (f i)).prod
  | [] => by simp [prodS, val_cons]
  | i :: v => by rw [prodS, val_mul, val_prodS x f v, List.map_cons, List.prod_cons]

theorem val_pos {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) {p : Sparse} (h : posS p = true) :
    0 < val x p := by
  simp only [posS, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hm : ∀ r ∈ p.map fun m => (m.1 : ℝ) * (m.2.map x).prod, 0 < r := by
    intro r hr
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    refine mul_pos (by exact_mod_cast h2 m hm) (List.prod_pos fun a ha => ?_)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact hx i
  refine List.sum_pos _ hm ?_
  cases p with
  | nil => simp at h1
  | cons m p => simp

/-- The coefficients depend only on the covariances and the means of the lines that occur. -/
theorem pairCoeff_below {c c' : Fin 9 → Fin 9 → ℝ} {μ μ' : Fin 9 → ℝ} {m : ℕ}
    (hc : ∀ i j : Fin 9, (i : ℕ) < m → (j : ℕ) < m → c i j = c' i j)
    (hμ : ∀ i : Fin 9, (i : ℕ) < m → μ i = μ' i) {P : List (Fin 9 × Fin 9)} (hP : P.length ≤ 3)
    (h : ∀ p ∈ P, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m) : pairCoeff c μ P = pairCoeff c' μ' P := by
  match P with
  | [] => rfl
  | [p] =>
    obtain ⟨a1, a2⟩ := h p (by simp)
    simp only [pairCoeff, hc _ _ a1 a2, hμ _ a1, hμ _ a2]
  | [p, q] =>
    obtain ⟨a1, a2⟩ := h p (by simp)
    obtain ⟨b1, b2⟩ := h q (by simp)
    simp only [pairCoeff, linkFree, linkMean, hc _ _ a1 a2, hc _ _ a1 b1, hc _ _ a1 b2,
      hc _ _ a2 b1, hc _ _ a2 b2, hc _ _ b1 b2, hμ _ a1, hμ _ a2, hμ _ b1, hμ _ b2]
  | [p, q, s] =>
    obtain ⟨a1, a2⟩ := h p (by simp)
    obtain ⟨b1, b2⟩ := h q (by simp)
    obtain ⟨d1, d2⟩ := h s (by simp)
    simp only [pairCoeff, linkFree, linkMean, chain, circle, hc _ _ a1 a2, hc _ _ a1 b1,
      hc _ _ a1 b2, hc _ _ a1 d1, hc _ _ a1 d2, hc _ _ a2 b1, hc _ _ a2 b2, hc _ _ a2 d1,
      hc _ _ a2 d2, hc _ _ b1 b2, hc _ _ b1 d1, hc _ _ b1 d2, hc _ _ b2 d1, hc _ _ b2 d2,
      hc _ _ d1 d2, hc _ _ b1 a1, hc _ _ b2 a1, hc _ _ b1 a2, hc _ _ b2 a2, hc _ _ d1 a1,
      hc _ _ d2 a1, hc _ _ d1 a2, hc _ _ d2 a2, hc _ _ d1 b1, hc _ _ d1 b2, hc _ _ d2 b1,
      hc _ _ d2 b2, hμ _ a1, hμ _ a2, hμ _ b1, hμ _ b2, hμ _ d1, hμ _ d2]
  | _ :: _ :: _ :: _ :: _ => simp at hP; omega

theorem val_secondAt (x : ℕ → ℝ) (r z : ℕ) (q : Sparse × Sparse × Sparse × Sparse)
    (k : Fin 4 → ℝ) (h : val x q.1 = 8 * k 0 ∧ val x q.2.1 = 8 * k 1 ∧ val x q.2.2.1 = 8 * k 2 ∧
      val x q.2.2.2 = 8 * k 3) :
    val x (TermData.secondAt r z q) = 8 * second (x r) k (x z) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [TermData.secondAt, val_append, val_scale, h0, h1, h2, h3, second, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil]
  push_cast
  ring

theorem second_list {A : Type} (r z c : ℝ) (L : List A) (w : A → ℝ) (F : A → Fin 4 → ℝ) :
    second r (fun k => c * (L.map fun g => w g * F g k).sum) z =
      c * (L.map fun g => w g * second r (F g) z).sum := by
  induction L with
  | nil => simp [second]
  | cons g L ih =>
    rw [List.map_cons, List.sum_cons, mul_add, ← ih]
    simp only [second, List.map_cons, List.sum_cons]
    ring

/-! ### Letters -/

namespace TermData

variable {S : Data} {k : ℕ} {C : TermData}

/-- The values of the letters. -/
def letterVal (C : TermData) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  val x (C.letter i).num / (val x C.inn ^ (C.letter i).inn * val x C.out ^ (C.letter i).out)

section Letters

variable {x : ℕ → ℝ} (hD : val x C.inn ≠ 0) (hU : val x C.out ≠ 0)

include hD hU

theorem val_clearMono : ∀ (v : List ℕ) (i j : ℕ) (p : Sparse), C.clearMono v i j = some p →
    val x p = (v.map (C.letterVal x)).prod * (val x C.inn ^ i * val x C.out ^ j)
  | [], i, j, p, h => by
    obtain rfl := Option.some.inj h
    rw [val_mul, val_powS, val_powS, List.map_nil, List.prod_nil, one_mul]
  | a :: v, i, j, p, h => by
    rw [clearMono] at h
    split at h
    · next hl =>
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [val_mul, val_clearMono v _ _ q hq, List.map_cons, List.prod_cons, letterVal]
      obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hl.1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hl.2
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, pow_add, pow_add]
      field_simp
    · exact absurd h (by simp)

theorem val_clear (i j : ℕ) : ∀ g p : Sparse, C.clear i j g = some p →
    val x p = val (C.letterVal x) g * (val x C.inn ^ i * val x C.out ^ j)
  | [], p, h => by
    obtain rfl := Option.some.inj h
    simp
  | m :: g, p, h => by
    rw [clear] at h
    split at h
    · next a b ha hb =>
      obtain rfl := Option.some.inj h
      rw [val_append, val_scale, val_clearMono hD hU _ _ _ _ ha, val_clear i j g b hb, val_cons,
        List.map_nil, List.prod_nil]
      ring
    · exact absurd h (by simp)

theorem val_isClear {g q p : Sparse} {i j : ℕ} (h : C.isClear g i j q p = true) :
    val (C.letterVal x) g * (val x C.inn ^ i * val x C.out ^ j) * val x q = val x p := by
  unfold isClear at h
  split at h
  · next r hr => rw [← val_eq h, val_mul, val_clear hD hU i j g r hr]
  · exact absurd h (by simp)

end Letters

/-! ### Soundness -/

/-- What connects the data of a loop with the loop `W.2` and its weight `W.1`, at the point `x`. -/
structure Fits (C : TermData) (x : ℕ → ℝ) (P : LoopData) (W : ℝ × Loop) : Prop where
  word : P.word = W.2.word.map wide
  table : P.table = W.2.table
  var : ∀ i, val x (P.var i) = massParam W.2.photon W.2.line i
  line : ∑ i, W.2.line i = val x (Sparse.total (List.range P.lines.length) P.lineSum)
  weight : W.1 * val x C.inn ^ (P.deg + 2) = val x P.full

section Sound

variable {p : (ℝ × ℝ) × (Fin 6 → ℝ)} {y : ℝ}

theorem point_pos (hp : p ∈ allParams 6) (hy : 0 < y) (i : ℕ) : 0 < point (nine p y) i := by
  unfold point
  split
  · next h =>
    have h1 : 0 < p.1.1 := hp.1.1
    have h2 : 0 < p.1.2 := hp.1.2
    have h3 : ∀ i, 0 < p.2 i := hp.2
    interval_cases i <;> simp [nine, *]
  · exact one_pos

variable {x : ℕ → ℝ}

/-- The value of a loop with its weight. -/
theorem val_loopSum (hD : 0 < val x C.inn) (hU : 0 < val x C.out)
    (hr : (C.letter 0).inn = 0 ∧ (C.letter 0).out = 1) (hz : C.letterVal x 1 = y ^ 2)
    {P : LoopData} {W : ℝ × Loop} (hf : Fits C x P W) (h : C.loopOK P = true) :
    val (C.letterVal x) (loopSum P) = val x C.inn ^ 2 * val x C.out ^ 2 * (W.1 *
      (8 * second (massRate W.2.word W.2.photon W.2.line)
        (pairsCoeff W.2.word W.2.table W.2.photon W.2.line) (y ^ 2))) ∧
    C.letterVal x 0 = massRate W.2.word W.2.photon W.2.line := by
  simp only [loopOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, hrad⟩, hlines⟩, hw⟩, htab⟩ := h
  have hD' := hD.ne'
  have hU' := hU.ne'
  set β := massParam W.2.photon W.2.line with hβ
  have vU : gU (lineRow P.word) β = val x C.out := by rw [← val_detV P.word hf.var, val_eq hd]
  have hne : gU (lineRow P.word) β ≠ 0 := vU ▸ hU'
  have vr : C.letterVal x 0 = rad (lineRow P.word) (lineExt P.word) β := by
    rw [letterVal, hr.1, hr.2, ← val_eq hrad, val_radV P.word hf.var hne, vU, pow_zero, one_mul,
      pow_one, mul_div_cancel_right₀ _ hU']
  have hmass : rad (lineRow P.word) (lineExt P.word) β =
      massRate W.2.word W.2.photon W.2.line := by rw [hf.word]; rfl
  refine ⟨?_, vr.trans hmass⟩
  let c' : Fin 9 → Fin 9 → ℝ := fun i j => val (C.letterVal x) (P.covAt i j) / 2
  let μ' : Fin 9 → ℝ := fun i => val (C.letterVal x) (P.meanAt i)
  have one : val x [(1, [])] = 1 := by simp [val_cons]
  have hμ (i : Fin 9) (hi : (i : ℕ) < P.lines.length) :
      mean (lineRow P.word) (lineExt P.word) β i = μ' i := by
    have h1 := ((hlines i (List.mem_finRange i)).resolve_left (not_not.mpr hi)).1
    have h2 := val_isClear hD' hU' h1
    rw [val_meanV P.word hf.var hne, vU, one, pow_zero, one_mul, pow_one, mul_one] at h2
    exact (mul_right_cancel₀ hU' h2).symm
  have hc (i j : Fin 9) (hi : (i : ℕ) < P.lines.length) (hj : (j : ℕ) < P.lines.length) :
      cov (lineRow P.word) β i j = c' i j := by
    have h1 := (((hlines i (List.mem_finRange i)).resolve_left (not_not.mpr hi)).2 j
      (List.mem_finRange j)).resolve_left (not_not.mpr hj)
    have h2 := val_isClear hD' hU' h1
    rw [val_covV P.word hf.var hne, vU, one, pow_zero, one_mul, pow_one, mul_one] at h2
    have h3 := mul_right_cancel₀ hU' h2
    simp only [c']
    rw [h3]
    ring
  have hweight : val (C.letterVal x) P.weight = val x C.inn ^ 2 * W.1 := by
    have h2 := val_isClear hD' hU' hw
    rw [one, ← hf.weight, pow_zero, mul_one, mul_one] at h2
    refine mul_right_cancel₀ (pow_ne_zero P.deg hD') ?_
    linear_combination h2
  have hco : pairsCoeff W.2.word W.2.table W.2.photon W.2.line = fun k =>
      (val x C.out)⁻¹ ^ 2 * (P.table.map fun r => (r.1 : ℝ) * pairCoeff c' μ' r.2 k).sum := by
    funext k
    have e : pairsCoeff W.2.word W.2.table W.2.photon W.2.line k =
        (gU (lineRow P.word) β)⁻¹ ^ 2 * (P.table.map fun r => (r.1 : ℝ) *
          pairCoeff (cov (lineRow P.word) β)
            (mean (lineRow P.word) (lineExt P.word) β) r.2 k).sum := by
      rw [hf.word, hf.table]; rfl
    rw [e, vU]
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun r hr => ?_))
    rw [pairCoeff_below hc hμ (htab r hr).1 (htab r hr).2]
  rw [hco, second_list, loopSum, val_mul, hweight, val_total, ← hmass, ← vr]
  have e : (P.table.map fun r => val (C.letterVal x) (scale r.1 []
      (secondAt 0 1 (coeffS P.covAt P.meanAt r.2)))).sum = 8 * (P.table.map fun r =>
        (r.1 : ℝ) * second (C.letterVal x 0) (pairCoeff c' μ' r.2) (y ^ 2)).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    rw [val_scale, val_secondAt _ _ _ _ _ (val_coeff _ (c := c') (m := μ')
      (fun i j => by simp only [c']; ring) (fun i => rfl) r.2), hz, List.map_nil, List.prod_nil]
    ring
  rw [e]
  field_simp

/-- The numerator of the table in the letters. -/
theorem val_num (hD : val x C.inn ≠ 0) (hU : val x C.out ≠ 0)
    {a : Fin 9 → ℝ} (hx : x = point a) (hpos : ∀ i, 0 < x i)
    (hy : atomVal S a C.y = y) (hz : C.letterVal x 1 = y ^ 2) (h : C.atomsOK S k = true) :
    val (C.letterVal x) (Sparse.total (S.tm k).num C.numMono) = val (atomVal S a) (ofNum (S.tm k).num) := by
  simp only [atomsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [val_total]
  unfold ofNum
  rw [val, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  rw [numMono, val_scale, val_prodS, List.map_nil, List.prod_nil, mul_one]
  refine congrArg _ ?_
  have key : ∀ p ∈ m.2, val (C.letterVal x) (C.atomPow p) = atomVal S a p.1 ^ p.2 := by
    intro p hp
    unfold atomPow
    split
    · next h3 =>
      rw [h3.1, hy, val_cons, val_nil, List.map_replicate, List.prod_replicate, hz, ← pow_mul,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3.2)]
      simp
    · next h3 =>
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ((h2 m hm p hp).resolve_left h3)
      have hl : p.1 < C.atoms.length := by
        by_contra hl
        simp [List.getD, List.getElem?_eq_none (not_lt.mp hl)] at hg
      have h4 := h1 p.1 hl
      rw [hg] at h4
      simp only [atomOK, Bool.and_eq_true, Bool.or_eq_true] at h4
      have hP := (val_pos hpos h4.1).ne'
      rw [val_powS, hg, Option.getD_some, atomVal, ← hx]
      refine congrArg (· ^ p.2) ((div_eq_iff hP).mpr ?_).symm
      rcases h4.2 with h5 | h5
      · have h5 := val_isClear hD hU h5
        rw [val_mul, val_mul, pow_one, pow_one] at h5
        refine mul_right_cancel₀ (mul_ne_zero hD hU) ?_
        linear_combination -h5
      · have h5 := val_isClear hD hU h5
        rw [val_mul, val_mul, val_powS, pow_one] at h5
        refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hD) hU) ?_
        linear_combination -h5
  change _ = ((m.2.flatMap fun p => List.replicate p.2 p.1).map (atomVal S a)).prod
  clear hm
  revert key
  generalize m.2 = Q
  intro key
  induction Q with
  | nil => rfl
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append,
      ih fun q hq => key q (List.mem_cons_of_mem _ hq), key p List.mem_cons_self,
      List.map_replicate, List.prod_replicate]

/-- **A subtraction term is the sum of weights times loops, if the four checks succeed** and if the
data describe the loops. -/
theorem termForm_of_check {T : Term} (h0 : C.frameOK S k = true) (h1 : C.atomsOK S k = true)
    (h2 : C.loopsOK = true) (h3 : C.numOK S k = true)
    (hf : ∀ p ∈ allParams 6, ∀ y : ℝ, 0 < y →
      val (point (nine p y)) C.energy = T.inside p.1.1 p.1.2 ∧
      List.Forall₂ (Fits C (point (nine p y))) C.loops (T.loops p.1.1 p.1.2 p.2)) :
    TermForm S k T := by
  intro p hp y hy
  obtain ⟨hen, hfit⟩ := hf p hp y hy
  have hpos := point_pos hp hy
  set x := point (nine p y) with hx
  simp only [frameOK, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnu, hD⟩, hU⟩, hu⟩, hlet⟩, hz⟩, hy1⟩, hy2⟩, hex⟩ := h0
  have hD := val_pos hpos hD
  have hU := val_pos hpos hU
  have vz : C.letterVal x 1 = y ^ 2 := by
    rw [letterVal, hlet.2.2.1, hlet.2.2.2, val_eq hz]
    simp [val_cons, hx, point, nine, sq]
  have vy : atomVal S (nine p y) C.y = y := by
    rw [atomVal, val_eq hy1, val_eq hy2]
    simp [val_cons, point, nine]
  set R := C.letterVal x 0 with hR
  have hloop : ∀ P ∈ C.loops, C.loopOK P = true := by
    simpa only [loopsOK, List.all_eq_true] using h2
  -- the numerator
  have hnum : val (atomVal S (nine p y)) (ofNum (S.tm k).num) = val x C.inn ^ 2 *
      val x C.out ^ 2 * ((T.loops p.1.1 p.1.2 p.2).map fun W => W.1 *
        (8 * second (massRate W.2.word W.2.photon W.2.line)
          (pairsCoeff W.2.word W.2.table W.2.photon W.2.line) (y ^ 2))).sum := by
    rw [← val_num hD.ne' hU.ne' hx hpos vy vz h1, total_eq h3, val_total]
    rw [← List.sum_map_mul_left]
    clear hex h3
    generalize C.loops = L at hfit hloop
    generalize T.loops p.1.1 p.1.2 p.2 = Q at hfit
    induction hfit with
    | nil => rfl
    | cons h _ ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        ih fun P hP => hloop P (List.mem_cons_of_mem _ hP),
        (val_loopSum hD hU ⟨hlet.1, hlet.2.1⟩ vz h (hloop _ List.mem_cons_self)).1]
  -- the determinant and the exponent
  have hpow : ev (S.p (S.tm k).u) (ThmR.ext (nine p y)) ^ (-(4 : ℂ) / 2) =
      (((val x C.inn * val x C.out)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [ev_ofPoly, val_eq hu, val_mul, show (-(4 : ℂ) / 2) = ((-2 : ℤ) : ℂ) by norm_num,
      Complex.cpow_intCast]
    push_cast
    rw [zpow_neg, inv_pow]
    rfl
  obtain ⟨X, hexp, hX⟩ : ∃ X : ℝ, ((S.tm k).ex.map fun e =>
      ev (S.p e.1) (ThmR.ext (nine p y)) / ev (S.p e.2) (ThmR.ext (nine p y))).sum = (X : ℂ) ∧
      ∀ P ∈ C.loops, X = T.inside p.1.1 p.1.2 +
        val x (Sparse.total (List.range P.lines.length) P.lineSum) + y ^ 2 * R := by
    split at hex
    · next a b c d hT =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hex
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hex
      have h5 := val_eq h3 x
      have hd := (val_pos hpos h4).ne'
      have e8 : ((([8, 8] : List ℕ).map x).prod) = y ^ 2 := by simp [hx, point, nine, sq]
      have e0 : val x [(1, [])] = 1 := by simp [val_cons]
      rw [val_mul, val_mul, val_scale, e8] at h5
      refine ⟨val x (ofPoly (S.p a)) + y ^ 2 * R, ?_, fun P hP => ?_⟩
      · rw [hT]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev_ofPoly]
        rw [val_eq h2, ← hx, e0, ← Complex.ofReal_div, ← Complex.ofReal_div, add_zero,
          ← Complex.ofReal_add, div_one]
        refine congrArg _ (congrArg _ ((div_eq_iff hd).mpr ?_))
        rw [hR, letterVal, hlet.1, hlet.2.1]
        have := hU.ne'
        field_simp
        rw [h5]
        push_cast
        ring
      · rw [val_eq (h1 P hP), val_append, hen]
    · exact absurd hex (by simp)
  have hdens : (only S k).dens 4 (nine p y) = ((val (atomVal S (nine p y)) (ofNum (S.tm k).num) *
      (val x C.inn * val x C.out)⁻¹ ^ 2 * Real.exp (-X) : ℝ) : ℂ) := by
    have e : (only S k).dens 4 (nine p y) =
        (∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1)) *
          ([S.tm k].map fun T => S.tval T 4 (ThmR.ext (nine p y))).sum := rfl
    have e1 : ∏ i : Fin 9, (nine p y i : ℂ) ^ (S.nu.getD i 0 - 1) = 1 := by
      rw [hnu]
      refine Finset.prod_eq_one fun i _ => ?_
      fin_cases i <;> simp
    rw [e, e1, one_mul, List.map_singleton, List.sum_singleton, Data.tval, num_atoms, hpow, hexp]
    push_cast
    rfl
  have hall : ∀ W ∈ T.loops p.1.1 p.1.2 p.2, X = T.inside p.1.1 p.1.2 + ∑ i, W.2.line i +
      y ^ 2 * massRate W.2.word W.2.photon W.2.line := by
    clear hex h3 hnum
    generalize C.loops = L at hfit hloop hX
    generalize T.loops p.1.1 p.1.2 p.2 = Q at hfit
    induction hfit with
    | nil => simp
    | cons h _ ih =>
      intro W hW
      rcases List.mem_cons.mp hW with rfl | hW
      · rw [hX _ List.mem_cons_self, h.line, hR,
          (val_loopSum hD hU ⟨hlet.1, hlet.2.1⟩ vz h (hloop _ List.mem_cons_self)).2]
      · exact ih (fun P hP => hloop P (List.mem_cons_of_mem _ hP))
          (fun P hP => hX P (List.mem_cons_of_mem _ hP)) W hW
  rw [hdens, Complex.ofReal_re, hnum, Term.sum]
  have e3 : ((T.loops p.1.1 p.1.2 p.2).map fun W => W.1 * W.2.second (y ^ 2)).sum =
      Real.exp (T.inside p.1.1 p.1.2 - X) * ((T.loops p.1.1 p.1.2 p.2).map fun W => W.1 *
        (8 * second (massRate W.2.word W.2.photon W.2.line)
          (pairsCoeff W.2.word W.2.table W.2.photon W.2.line) (y ^ 2))).sum := by
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun W hW => ?_)
    rw [Loop.second, expCurve_second, hall W hW, show T.inside p.1.1 p.1.2 -
      (T.inside p.1.1 p.1.2 + ∑ i, W.2.line i + y ^ 2 * massRate W.2.word W.2.photon W.2.line) =
        -∑ i, W.2.line i + -(y ^ 2 * massRate W.2.word W.2.photon W.2.line) by ring, Real.exp_add]
    ring
  rw [e3, sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]
  have := hD.ne'
  have := hU.ne'
  field_simp
  refine congrArg List.sum (List.map_congr_left fun W _ => ?_)
  ring

end Sound

end TermData

end

end QED.FourLoop.QuenchedLoop.Electron
end
