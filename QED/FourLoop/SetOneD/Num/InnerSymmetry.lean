/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerSymmetry
public import QED.FourLoop.SetOneD.InnerClasses
public import QED.FourLoop.SetOneD.Num.InnerBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rotated and reflected loops with at most one photon in the dimension `d`

* `LoopMove`: the comparison of the lines and of the tables of two words, with coefficients that are
  polynomials in `d`. It is decidable;
* `LoopMove.same`, `LoopMove.rest`: it gives the same coefficients and the same integral;
* `onePart_classes`: the sum over the 12 words with one photon and one mass insertion, with one word
  for each class of rotated and reflected words;
* `plain_turn`, `mass_turn`, `double_turn`: the pairs of the other words.
-/

@[expose] public section

open MeasureTheory Matrix QED.WickModel
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (massRow massExt massParam massRate cov mean orderPair
  normal sortPairs_perm pairCode pairCode_injective innerLine innerSign innerChange present
  param_absent param_move gMat_absent posDef_mass present_low cov_absent mean_absent rad_absent
  Relines SameLoop loopRest cov_symm linkMean expRest)

noncomputable section

variable {n m : ℕ} {d : ℝ}

/-! ### Normal forms of products -/

section Coefficients

variable {c c' : Fin 9 → Fin 9 → ℝ} {μ μ' : Fin 9 → ℝ}

theorem pairCoeff_order (hc : ∀ i j, c i j = c j i) {P : List (Fin 9 × Fin 9)}
    (hP : P.length ≤ 2) : pairCoeff d c μ (P.map orderPair) = pairCoeff d c μ P := by
  match P with
  | [] => rfl
  | [p] =>
    simp only [List.map_cons, List.map_nil, orderPair]
    split
    · rfl
    · simp only [pairCoeff, hc p.2 p.1, mul_comm (μ p.2)]
  | [p, q] =>
    funext k
    simp only [List.map_cons, List.map_nil, orderPair]
    split <;> split <;> fin_cases k <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, pairCoeff,
        linkFree, linkMean, hc p.2 p.1, hc q.2 q.1] <;> ring
  | _ :: _ :: _ :: _ => exact absurd hP (by simp only [List.length_cons]; omega)

theorem pairCoeff_perm (hc : ∀ i j, c i j = c j i) {P Q : List (Fin 9 × Fin 9)}
    (hP : P.length ≤ 2) (h : Q.Perm P) : pairCoeff d c μ Q = pairCoeff d c μ P := by
  rw [← List.mem_permutations'] at h
  match P with
  | [] => simp at h; rw [h]
  | [p] => simp at h; rw [h]
  | [p, q] =>
    simp at h
    rcases h with rfl | rfl
    · rfl
    · funext k
      fin_cases k <;>
        simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, pairCoeff,
        linkFree, linkMean, hc q.1 p.1, hc q.1 p.2, hc q.2 p.1, hc q.2 p.2] <;>
        ring
  | _ :: _ :: _ :: _ => exact absurd hP (by simp only [List.length_cons]; omega)

theorem pairCoeff_normal (hc : ∀ i j, c i j = c j i) {P : List (Fin 9 × Fin 9)}
    (hP : P.length ≤ 2) : pairCoeff d c μ (normal P) = pairCoeff d c μ P :=
  (pairCoeff_perm hc (by simpa using hP) (sortPairs_perm _)).trans (pairCoeff_order hc hP)

/-- The coefficients depend on the lines in the products only, and they are even in the means. -/
theorem pairCoeff_signs {S : Fin 9 → Fin 9} {u : ℝ} (hu : u * u = 1)
    (hc : ∀ i j : Fin 9, (i : ℕ) < m → (j : ℕ) < m → c' i j = c (S i) (S j))
    (hm : ∀ i : Fin 9, (i : ℕ) < m → μ' i = u * μ (S i)) {P : List (Fin 9 × Fin 9)}
    (hP : P.length ≤ 2) (h6 : ∀ p ∈ P, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m) :
    pairCoeff d c' μ' P = pairCoeff d c μ (P.map (Prod.map S S)) := by
  have hu' : u = 1 ∨ u = -1 := mul_self_eq_one_iff.mp hu
  match P with
  | [] => rfl
  | [p] =>
    obtain ⟨p1, p2⟩ := h6 p (by simp)
    rcases hu' with rfl | rfl <;> funext k <;> fin_cases k <;>
      simp [pairCoeff, hc, hm, p1, p2]
  | [p, q] =>
    obtain ⟨p1, p2⟩ := h6 p (by simp)
    obtain ⟨q1, q2⟩ := h6 q (by simp)
    rcases hu' with rfl | rfl <;> funext k <;> fin_cases k <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, pairCoeff,
        linkFree, linkMean, hc, hm, p1, p2, q1, q2]
  | _ :: _ :: _ :: _ => exact absurd hP (by simp only [List.length_cons]; omega)

end Coefficients

/-! ### The comparison of two words -/

/-- The rows of a table with products in a normal form, as numbers. -/
def tableCodes (S : Fin 9 → Fin 9) (A : Pairs) : List (List ℤ × ℕ) :=
  A.map fun r => (r.1, pairCode (normal (r.2.map (Prod.map S S))))

/-- Every product has at most two factors, and only the first `m` lines occur. -/
def LowRows (m : ℕ) (A : Pairs) : Prop :=
  ∀ r ∈ A, r.2.length ≤ 2 ∧ ∀ p ∈ r.2, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m

/-- **The word `l` is the word `w`** after the permutation `σ` of the electron lines, the signs `u`
and `v` and the change of the loop momentum with `c` and `a`. -/
def LoopMove (hm : m ≤ 6) (w l : List (Letter n)) (σ : Equiv.Perm (Fin m)) (u v c a : ℤ) : Prop :=
  let S := innerLine hm σ
  let s := innerSign u v
  let T := innerChange u v c
  (∀ i j, S i = S j → i = j) ∧ (∀ i, s i * s i = 1) ∧
  (∀ i b, present m (massRow l) i b = s i * ∑ d, present m (massRow w) (S i) d * T d b) ∧
  (∀ i, present m (massExt l) i = s i * (present m (massExt w) (S i) +
    ∑ d, present m (massRow w) (S i) d * (![a, 0, 0] : Fin 3 → ℤ) d)) ∧
  (∀ b d, ∑ k, T b k * T k d = if b = d then 1 else 0) ∧
  LowRows m (traceTable w) ∧ LowRows m (traceTable l) ∧
    (tableCodes S (traceTable l)).Perm (tableCodes id (traceTable w))

instance (hm : m ≤ 6) (w l : List (Letter n)) (σ : Equiv.Perm (Fin m)) (u v c a : ℤ) :
    Decidable (LoopMove hm w l σ u v c a) := by
  unfold LoopMove LowRows
  infer_instance

/-- The coefficients of the word `l`, with the exponential of the lines. -/
def wordCoeff (d : ℝ) (l : List (Letter n)) (t : Fin n → ℝ) (α : Fin m → ℝ) (k : Fin 4) : ℝ :=
  Real.exp (-∑ i, α i) * pairsCoeff d l (traceTable l) t α k

/-- The sums over two tables that agree after the permutation `S` of the lines. -/
theorem table_same {A B : Pairs} (hA : LowRows m A) (hB : LowRows m B) {S : Fin 9 → Fin 9}
    (hp : (tableCodes S B).Perm (tableCodes id A)) {C c' : Fin 9 → Fin 9 → ℝ} {M μ' : Fin 9 → ℝ}
    (hc : ∀ i j, C i j = C j i) {u : ℝ} (hu : u * u = 1)
    (ec : ∀ i j : Fin 9, (i : ℕ) < m → (j : ℕ) < m → c' i j = C (S i) (S j))
    (em : ∀ i : Fin 9, (i : ℕ) < m → μ' i = u * M (S i)) (k : Fin 4) :
    (B.map fun r => polyAt r.1 d * pairCoeff d c' μ' r.2 k).sum =
      (A.map fun r => polyAt r.1 d * pairCoeff d C M r.2 k).sum := by
  have e1 (r) (hr : r ∈ B) : pairCoeff d c' μ' r.2 =
      pairCoeff d C M (normal (r.2.map (Prod.map S S))) := by
    obtain ⟨r2, rm⟩ := hB r hr
    rw [pairCoeff_normal hc (by simpa using r2)]
    exact pairCoeff_signs hu ec em r2 rm
  have e2 (r) (hr : r ∈ A) : pairCoeff d C M r.2 =
      pairCoeff d C M (normal (r.2.map (Prod.map id id))) := by
    rw [Prod.map_id, List.map_id, pairCoeff_normal hc (hA r hr).1]
  have hi : Function.Injective (Prod.map id pairCode :
      List ℤ × List (Fin 9 × Fin 9) → List ℤ × ℕ) :=
    Function.injective_id.prodMap pairCode_injective
  have hq : (B.map fun r => (r.1, normal (r.2.map (Prod.map S S)))).Perm
      (A.map fun r => (r.1, normal (r.2.map (Prod.map id id)))) := by
    rw [← List.map_perm_map_iff hi, List.map_map, List.map_map]
    exact hp
  have key := (hq.map fun r => polyAt r.1 d * pairCoeff d C M r.2 k).sum_eq
  rw [List.map_map, List.map_map] at key
  refine (congrArg List.sum (List.map_congr_left fun r hr => ?_)).trans
    (key.trans (congrArg List.sum (List.map_congr_left fun r hr => ?_)))
  · rw [e1 r hr]; rfl
  · rw [e2 r hr]; rfl

/-- **Words that agree in the comparison have the same rate and the same coefficients.** -/
theorem LoopMove.same {w l : List (Letter n)} {σ : Equiv.Perm (Fin m)} {u v c a : ℤ} (hm : m ≤ 6)
    (h0 : 0 < m) (h : LoopMove hm w l σ u v c a) : SameLoop (wordCoeff d) w l σ := by
  obtain ⟨h1, h2, h3, h4, h5, hA, hB, hp⟩ := h
  intro t α ht hα
  set S := innerLine hm σ with hS
  have hr : Relines (present m (massRow w)) (present m (massRow l)) (present m (massExt w))
      (present m (massExt l)) S (innerSign u v) (innerChange u v c) (innerChange u v c)
      ![a, 0, 0] :=
    ⟨fun i j => h1 i j, h2, h3, h4, Matrix.ext fun b d => by
      rw [Matrix.mul_apply, h5, Matrix.one_apply]⟩
  have hu : (u : ℝ) * u = 1 := hr.sq 0
  have aw := param_absent t α (massRow w)
  have aw' := param_absent t α (massExt w)
  have al := param_absent t (α ∘ σ) (massRow l)
  have al' := param_absent t (α ∘ σ) (massExt l)
  have hD : IsUnit (gMat (present m (massRow w)) (massParam t α)).det := by
    rw [← gMat_absent aw]
    exact (posDef_mass w h0 hm ht hα).isUnit.map Matrix.detMonoidHom
  have hSm {i : Fin 9} (hi : (i : ℕ) < m) : (S i : ℕ) < m := by
    rw [hS, innerLine, dite_eq_left hi]
    exact (σ _).2
  have hs {i : Fin 9} (hi : (i : ℕ) < m) : innerSign u v i = u :=
    ite_eq_left (hi.trans_le hm)
  refine ⟨?_, fun k => ?_⟩
  · rw [massRate, massRate, rad_absent al al', rad_absent aw aw', param_move hm, hr.rad_eq hD]
  have hU : gU (massRow l) (massParam t (α ∘ σ)) = gU (massRow w) (massParam t α) := by
    have := hr.gU_sq (β := massParam t α)
    rwa [← param_move hm, gU, gU, ← gMat_absent al, ← gMat_absent aw] at this
  have hsum : ∑ i, (α ∘ σ) i = ∑ i, α i := Equiv.sum_comp σ α
  simp only [wordCoeff, pairsCoeff]
  rw [hU, hsum]
  congr 2
  set C := cov (massRow w) (massParam t α) with hC
  set M := mean (massRow w) (massExt w) (massParam t α) with hM
  have hc (i j) : C i j = C j i := cov_symm _ i j
  have ec {i j : Fin 9} (hi : (i : ℕ) < m) (hj : (j : ℕ) < m) :
      cov (massRow l) (massParam t (α ∘ σ)) i j = C (S i) (S j) := by
    rw [cov_absent al (present_low _ hi) (present_low _ hj), param_move hm, hr.cov_eq, hs hi,
      hs hj, hu, one_mul, hC, cov_absent aw (present_low _ (hSm hi)) (present_low _ (hSm hj))]
  have em {i : Fin 9} (hi : (i : ℕ) < m) :
      mean (massRow l) (massExt l) (massParam t (α ∘ σ)) i = u * M (S i) := by
    rw [mean_absent al al' (present_low _ hi) (present_low _ hi), param_move hm, hr.mean_eq hD,
      hs hi, hM, mean_absent aw aw' (present_low _ (hSm hi)) (present_low _ (hSm hi))]
  exact table_same hA hB hp hc hu (fun i j hi hj => ec hi hj) (fun i hi => em hi) k

theorem loopRest_word (l : List (Letter n)) (t : Fin n → ℝ) (s : ℝ) :
    loopRest (m := m) (wordCoeff d) l t s =
      ∫ α in posT m, loopPart d l (traceTable l) t s α := by
  simp only [loopRest, loopPart]
  congr 1
  funext α
  rw [← Electron.expRest_mul]
  rfl

/-- **The integrals of rotated and reflected loops are equal.** -/
theorem LoopMove.rest {w l : List (Letter n)} {σ : Equiv.Perm (Fin m)} {u v c a : ℤ} (hm : m ≤ 6)
    (h0 : 0 < m) (h : LoopMove hm w l σ u v c a) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) (d s : ℝ) :
    ∫ α in posT m, loopPart d l (traceTable l) t s α =
      ∫ α in posT m, loopPart d w (traceTable w) t s α := by
  rw [← loopRest_word, ← loopRest_word]
  exact (h.same hm h0).rest ht s

/-! ### The pairs of words -/

/-- The integral of the loop of a word in `m` lines. -/
abbrev wordInt (d : ℝ) (m : ℕ) (l : List (Letter n)) (t : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∫ α in posT m, loopPart d l (traceTable l) t s α

/-- **The loops with one photon and one mass insertion**: the sum over the 12 words with one word
for each class of rotated and reflected words. -/
theorem onePart_classes {b : ℝ} (hb : 0 < b) (d s : ℝ) :
    let e := Letter.leg (n := 1)
    let a := Letter.light (n := 1) 0
    let x := Letter.mass (n := 1)
    let L := fun w => wordInt d 5 w ![b] s
    ∑ l ∈ loopWords 1 1, L l = 2 * L [e, x, a, a] + 2 * L [e, a, a, x] + 2 * L [e, a, x, a] +
      4 * L [a, e, a, x] + L [x, e, a, a] + L [a, a, e, x] := by
  intro e a x L
  have ht : ∀ i, 0 < (![b] : Fin 1 → ℝ) i := fun i => by fin_cases i; exact hb
  have k1 : L [x, a, a, e] = L [e, x, a, a] := LoopMove.rest
    (σ := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩) (u := -1) (v := -1)
      (c := 0) (a := -1) (by decide) (by decide) (by decide +kernel) ht d s
  have k2 : L [a, a, x, e] = L [e, a, a, x] := LoopMove.rest
    (σ := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩) (u := -1) (v := -1)
      (c := 0) (a := -1) (by decide) (by decide) (by decide +kernel) ht d s
  have k3 : L [a, x, a, e] = L [e, a, x, a] := LoopMove.rest
    (σ := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩) (u := -1) (v := -1)
      (c := 0) (a := -1) (by decide) (by decide) (by decide +kernel) ht d s
  have k4 : L [x, a, e, a] = L [a, e, a, x] := LoopMove.rest
    (σ := ⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩) (u := -1) (v := -1)
      (c := 0) (a := -1) (by decide) (by decide) (by decide +kernel) ht d s
  have k5 : L [a, e, x, a] = L [a, e, a, x] := LoopMove.rest
    (σ := ⟨![1, 0, 4, 3, 2], ![1, 0, 4, 3, 2], by decide, by decide⟩) (u := 1) (v := -1)
      (c := 1) (a := 0) (by decide) (by decide) (by decide +kernel) ht d s
  have k6 : L [a, x, e, a] = L [a, e, a, x] := LoopMove.rest
    (σ := ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩) (u := -1) (v := 1)
      (c := -1) (a := -1) (by decide) (by decide) (by decide +kernel) ht d s
  rw [Electron.loopWords_one_one, List.sum_toFinset _ (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linear_combination k1 + k2 + k3 + k4 + k5 + k6

/-- The two words with one photon and no mass insertion that differ by a rotation. -/
theorem plain_turn {b : ℝ} (hb : 0 < b) (d s : ℝ) :
    wordInt d 4 [.light 0, .light 0, .leg] ![b] s =
      wordInt d 4 [.leg, .light 0, .light 0] ![b] s :=
  LoopMove.rest (σ := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩) (u := -1) (v := -1)
    (c := 0) (a := -1) (by decide) (by decide) (by decide +kernel)
    (fun i => by fin_cases i; exact hb) d s

/-- The two words with one mass insertion and no photon. -/
theorem mass_turn (d s : ℝ) : wordInt (n := 0) d 3 [.mass, .leg] ![] s =
    wordInt (n := 0) d 3 [.leg, .mass] ![] s :=
  LoopMove.rest (σ := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩) (u := -1) (v := 1)
    (c := 0) (a := -1) (by decide) (by decide) (by decide +kernel) (fun i => i.elim0) d s

/-- The words with two mass insertions next to each other. -/
theorem double_turn (d s : ℝ) : wordInt (n := 0) d 4 [.mass, .mass, .leg] ![] s =
    wordInt (n := 0) d 4 [.leg, .mass, .mass] ![] s :=
  LoopMove.rest (σ := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩) (u := -1) (v := 1)
    (c := 0) (a := -1) (by decide) (by decide) (by decide +kernel) (fun i => i.elim0) d s

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
