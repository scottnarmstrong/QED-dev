/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronMoves
public import QED.FourLoop.SetOneD.InnerWords
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotated and reflected loops with at most one photon are equal

A rotation or a reflection of a loop permutes its lines, with a change of the loop momentum and of
the sign of the momentum of the photon.

* `LoopMove`: the comparison of the lines and of the tables of two words. It is decidable;
* `LoopMove.same`: it gives the same rate and the same coefficients;
* `lowerSymmetry`: the comparison for the pairs of words in `LowerSymmetry`, by the kernel.
-/

@[expose] public section

open MeasureTheory Matrix
open QED.ThreeLoopE.SetEGauss
open QED.ChainProof.SetEThree (posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

variable {n m : ℕ}

/-! ### Lines with the parameter zero -/

section Absent

variable {L L' : Fin 9 → Fin 3 → ℤ} {e e' : Fin 9 → ℤ} {β : Fin 9 → ℝ}

theorem gMat_absent (h : ∀ i, β i = 0 ∨ L i = L' i) : gMat L β = gMat L' β := by
  ext a b
  simp only [gMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => by rcases h i with h | h <;> simp [h]

theorem gVec_absent (h : ∀ i, β i = 0 ∨ L i = L' i) (h' : ∀ i, β i = 0 ∨ e i = e' i) :
    gVec L e β = gVec L' e' β := by
  funext a
  simp only [gVec]
  exact Finset.sum_congr rfl fun i _ => by
    rcases h i with h | h <;> rcases h' i with h' | h' <;> simp [h, h']

theorem rad_absent (h : ∀ i, β i = 0 ∨ L i = L' i) (h' : ∀ i, β i = 0 ∨ e i = e' i) :
    rad L e β = rad L' e' β := by
  simp only [rad, gF, gU, gMat_absent h, gVec_absent h h']
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rcases h' i with h' | h' <;> simp [h']

theorem cov_absent (h : ∀ i, β i = 0 ∨ L i = L' i) {i j : Fin 9} (hi : L i = L' i)
    (hj : L j = L' j) : cov L β i j = cov L' β i j := by
  simp only [cov, gC, gU, gMat_absent h, hi, hj]

theorem mean_absent (h : ∀ i, β i = 0 ∨ L i = L' i) (h' : ∀ i, β i = 0 ∨ e i = e' i) {i : Fin 9}
    (hi : L i = L' i) (hi' : e i = e' i) : mean L e β i = mean L' e' β i := by
  simp only [mean, gS, gU, gMat_absent h, gVec_absent h h', hi, hi']

end Absent

/-- The electron lines from the line `m` on, which do not occur, replaced by zero. -/
def present {A : Type*} [Zero A] (m : ℕ) (L : Fin 9 → A) : Fin 9 → A := fun i =>
  if m ≤ (i : ℕ) ∧ (i : ℕ) < 6 then 0 else L i

theorem present_low {A : Type*} [Zero A] (L : Fin 9 → A) {i : Fin 9} (hi : (i : ℕ) < m) :
    L i = present m L i := by
  rw [present, ite_eq_right fun h => absurd h.1 (by omega)]

theorem param_low (t : Fin n → ℝ) (α : Fin m → ℝ) {i : Fin 9} (hm : m ≤ 6) (hi : (i : ℕ) < m) :
    massParam t α i = α ⟨i, hi⟩ := by
  have h6 : (i : ℕ) < 6 := by omega
  fin_cases i <;> first
    | exact absurd h6 (by decide)
    | (change dite _ _ _ = _; exact dite_eq_left hi)

theorem param_zero (t : Fin n → ℝ) (α : Fin m → ℝ) {i : Fin 9} (hi : ¬(i : ℕ) < m)
    (h6 : (i : ℕ) < 6) : massParam t α i = 0 := by
  fin_cases i <;> first
    | exact absurd h6 (by decide)
    | exact dite_eq_right hi

theorem param_high (t : Fin n → ℝ) (α α' : Fin m → ℝ) {i : Fin 9} (hi : ¬(i : ℕ) < m) :
    massParam t α i = massParam t α' i := by
  by_cases h6 : (i : ℕ) < 6
  · rw [param_zero t α hi h6, param_zero t α' hi h6]
  · fin_cases i <;> first
      | exact absurd (by decide) h6
      | rfl

theorem param_absent (t : Fin n → ℝ) (α : Fin m → ℝ) {A : Type*} [Zero A] (L : Fin 9 → A)
    (i : Fin 9) : massParam t α i = 0 ∨ L i = present m L i := by
  by_cases h : m ≤ (i : ℕ) ∧ (i : ℕ) < 6
  · exact .inl (param_zero t α (by omega) h.2)
  · exact .inr (ite_eq_right h).symm

/-- The matrix of the lines is positive for a word with at least one electron line. -/
theorem posDef_mass (l : List (Letter n)) (hm : 0 < m) (hm' : m ≤ 6) {t : Fin n → ℝ}
    {α : Fin m → ℝ} (ht : ∀ i, 0 < t i) (hα : α ∈ posT m) :
    (gMat (massRow l) (massParam t α)).PosDef := by
  have hα' : ∀ i, 0 < α i := hα
  have p0 : 0 < massParam t α 0 := by rw [param_low t α hm' hm]; exact hα' _
  have pt (j : Fin 2) : 0 < (if h : (j : ℕ) < n then t ⟨j, h⟩ else 1) := by
    split_ifs
    · exact ht _
    · exact one_pos
  have p6 : 0 < massParam t α 6 := pt 0
  have p7 : 0 < massParam t α 7 := pt 1
  have hβ (i : Fin 9) : 0 ≤ massParam t α i := by
    by_cases hi : (i : ℕ) < m
    · rw [param_low t α hm' hi]; exact (hα' _).le
    · rw [param_high t α 0 hi]
      fin_cases i <;> first
        | exact (pt 0).le
        | exact (pt 1).le
        | exact le_rfl
        | (change 0 ≤ dite _ _ _; split_ifs <;> exact le_rfl)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun a c => ?_)
    fun x hx => ?_
  · simp only [gMat, Matrix.of_apply, star_trivial, mul_comm]
  have e : star x ⬝ᵥ gMat (massRow l) (massParam t α) *ᵥ x =
      ∑ i, massParam t α i * (∑ a, (massRow l i a : ℝ) * x a) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, gMat, Matrix.of_apply, Fin.sum_univ_three,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have key : ∃ i, 0 < massParam t α i ∧ ∑ a, (massRow l i a : ℝ) * x a ≠ 0 := by
    by_cases h1 : x 1 = 0
    · by_cases h2 : x 2 = 0
      · refine ⟨0, p0, ?_⟩
        have h0 : x 0 ≠ 0 := fun h0 => hx (by funext a; fin_cases a <;> assumption)
        simpa [massRow, lineRow, Fin.sum_univ_three, h1, h2] using h0
      · exact ⟨7, p7, by simpa [massRow, lineRow, Fin.sum_univ_three] using h2⟩
    · exact ⟨6, p6, by simpa [massRow, lineRow, Fin.sum_univ_three] using h1⟩
  obtain ⟨i, h1, h2⟩ := key
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hβ j) (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos h1 (by positivity)⟩

/-! ### The comparison of two words -/

/-- The permutation `σ` of the `m` electron lines on the nine lines. -/
def innerLine (hm : m ≤ 6) (σ : Equiv.Perm (Fin m)) (i : Fin 9) : Fin 9 :=
  if h : (i : ℕ) < m then ⟨σ ⟨i, h⟩, (σ ⟨i, h⟩).2.trans_le (hm.trans (by norm_num))⟩ else i

theorem param_move (hm : m ≤ 6) (σ : Equiv.Perm (Fin m)) (t : Fin n → ℝ) (α : Fin m → ℝ) :
    massParam t (α ∘ σ) = massParam t α ∘ innerLine hm σ := by
  funext i
  rw [Function.comp_apply, innerLine]
  split_ifs with h
  · rw [param_low t _ hm h, param_low t _ hm (σ ⟨i, h⟩).2]
    rfl
  · exact param_high t _ _ h

/-- The signs of the nine lines: `u` for the electron lines and `v` for the photon. -/
def innerSign (u v : ℤ) (i : Fin 9) : ℤ :=
  if (i : ℕ) < 6 then u else if (i : ℕ) = 6 then v else 1

/-- The change of the loop momenta. -/
def innerChange (u v c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![u, c, 0; 0, v, 0; 0, 0, 1]

/-- The rows of a table with products in a normal form, as numbers. -/
def tableCodes (S : Fin 9 → Fin 9) (A : List (ℤ × List (Fin 9 × Fin 9))) : List (ℤ × ℕ) :=
  A.map fun r => (r.1, pairCode (normal (r.2.map (Prod.map S S))))

/-- Every product has at most two factors, and only the first `m` lines occur. -/
def LowRows (m : ℕ) (A : List (ℤ × List (Fin 9 × Fin 9))) : Prop :=
  ∀ r ∈ A, r.2.length ≤ 2 ∧ ∀ p ∈ r.2, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m

/-- **The word `l` with the table `B` is the word `w` with the table `A`** after the permutation `σ`
of the electron lines, the signs `u` and `v` and the change of the loop momentum with `c` and
`a`. -/
def LoopMove (hm : m ≤ 6) (A B : List (ℤ × List (Fin 9 × Fin 9))) (w l : List (Letter n))
    (σ : Equiv.Perm (Fin m)) (u v c a : ℤ) : Prop :=
  let S := innerLine hm σ
  let s := innerSign u v
  let T := innerChange u v c
  (∀ i j, S i = S j → i = j) ∧ (∀ i, s i * s i = 1) ∧
  (∀ i b, present m (massRow l) i b = s i * ∑ d, present m (massRow w) (S i) d * T d b) ∧
  (∀ i, present m (massExt l) i = s i * (present m (massExt w) (S i) +
    ∑ d, present m (massRow w) (S i) d * (![a, 0, 0] : Fin 3 → ℤ) d)) ∧
  (∀ b d, ∑ k, T b k * T k d = if b = d then 1 else 0) ∧
  LowRows m A ∧ LowRows m B ∧ (tableCodes S B).Perm (tableCodes id A)

instance (hm : m ≤ 6) (A B : List (ℤ × List (Fin 9 × Fin 9))) (w l : List (Letter n))
    (σ : Equiv.Perm (Fin m)) (u v c a : ℤ) : Decidable (LoopMove hm A B w l σ u v c a) := by
  unfold LoopMove LowRows
  infer_instance

theorem pairCoeff_low_lines {c c' : Fin 9 → Fin 9 → ℝ} {M M' : Fin 9 → ℝ} {P : List (Fin 9 × Fin 9)}
    (h2 : P.length ≤ 2) (hP : ∀ p ∈ P, (p.1 : ℕ) < m ∧ (p.2 : ℕ) < m)
    (hc : ∀ i j : Fin 9, (i : ℕ) < m → (j : ℕ) < m → c i j = c' i j)
    (hm : ∀ i : Fin 9, (i : ℕ) < m → M i = M' i) : pairCoeff c M P = pairCoeff c' M' P := by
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
  | _ :: _ :: _ :: _ => exact absurd h2 (by simp only [List.length_cons]; omega)

/-- The coefficients of the word `l` with the table `A`. -/
def innerCoeff (A : List (Letter n) → List (ℤ × List (Fin 9 × Fin 9))) (l : List (Letter n))
    (t : Fin n → ℝ) (α : Fin m → ℝ) (k : Fin 4) : ℝ :=
  let β := massParam t α
  (gU (massRow l) β)⁻¹ ^ 2 * Real.exp (-∑ i, α i) * ((A l).map fun r =>
    (r.1 : ℝ) * pairCoeff (cov (massRow l) β) (mean (massRow l) (massExt l) β) r.2 k).sum

/-- **Words that agree in the comparison have the same rate and the same coefficients.** -/
theorem LoopMove.same {A : List (Letter n) → List (ℤ × List (Fin 9 × Fin 9))}
    {w l : List (Letter n)} {σ : Equiv.Perm (Fin m)} {u v c a : ℤ} (hm : m ≤ 6) (h0 : 0 < m)
    (h : LoopMove hm (A w) (A l) w l σ u v c a) : SameLoop (innerCoeff A) w l σ := by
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
  simp only [innerCoeff]
  rw [hU, hsum]
  congr 1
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
  have e1 (r) (hr : r ∈ A l) : pairCoeff (cov (massRow l) (massParam t (α ∘ σ)))
      (mean (massRow l) (massExt l) (massParam t (α ∘ σ))) r.2 =
        pairCoeff C M (normal (r.2.map (Prod.map S S))) := by
    obtain ⟨r2, rm⟩ := hB r hr
    have r3 : r.2.length ≤ 3 := r2.trans (by norm_num)
    rw [pairCoeff_normal hc (by simpa using r3),
      pairCoeff_low_lines (c' := fun i j => C (S i) (S j)) (M' := fun i => u * M (S i)) r2 rm
        (fun i j hi hj => ec hi hj) fun i hi => em hi]
    exact pairCoeff_signs (c := C) (m := M) (S := S) hu
      (fun _ _ _ _ => rfl) (fun _ _ => rfl) r3 fun p hp =>
      ⟨(rm p hp).1.trans_le hm, (rm p hp).2.trans_le hm⟩
  have e2 (r) (hr : r ∈ A w) : pairCoeff C M r.2 =
      pairCoeff C M (normal (r.2.map (Prod.map id id))) := by
    rw [Prod.map_id, List.map_id, pairCoeff_normal hc ((hA r hr).1.trans (by norm_num))]
  have hi : Function.Injective (Prod.map id pairCode :
      ℤ × List (Fin 9 × Fin 9) → ℤ × ℕ) := Function.injective_id.prodMap pairCode_injective
  have hq : ((A l).map fun r => (r.1, normal (r.2.map (Prod.map S S)))).Perm
      ((A w).map fun r => (r.1, normal (r.2.map (Prod.map id id)))) := by
    rw [← List.map_perm_map_iff hi, List.map_map, List.map_map]
    exact hp
  have key := (hq.map fun r => (r.1 : ℝ) * pairCoeff C M r.2 k).sum_eq
  rw [List.map_map, List.map_map] at key
  refine (congrArg List.sum (List.map_congr_left fun r hr => ?_)).trans
    (key.trans (congrArg List.sum (List.map_congr_left fun r hr => ?_)))
  · rw [e1 r hr]; rfl
  · rw [e2 r hr]; rfl

/-! ### The pairs of words -/

/-- **Rotated and reflected loops with at most one photon are equal.** -/
theorem lowerSymmetry : LowerSymmetry := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩,
      LoopMove.same (A := massTable) (u := -1) (v := -1) (c := 0) (a := -1) (by decide) (by decide)
        (by decide +kernel)⟩
  · exact ⟨⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩,
      LoopMove.same (A := massTable) (u := -1) (v := -1) (c := 0) (a := -1) (by decide) (by decide)
        (by decide +kernel)⟩
  · exact ⟨⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩,
      LoopMove.same (A := massTable) (u := -1) (v := -1) (c := 0) (a := -1) (by decide) (by decide)
        (by decide +kernel)⟩
  · exact ⟨⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩,
      LoopMove.same (A := massTable) (u := -1) (v := -1) (c := 0) (a := -1) (by decide) (by decide)
        (by decide +kernel)⟩
  · exact ⟨⟨![1, 0, 4, 3, 2], ![1, 0, 4, 3, 2], by decide, by decide⟩,
      LoopMove.same (A := massTable) (u := 1) (v := -1) (c := 1) (a := 0) (by decide) (by decide)
        (by decide +kernel)⟩
  · exact ⟨⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩,
      LoopMove.same (A := massTable) (u := -1) (v := 1) (c := -1) (a := -1) (by decide) (by decide)
        (by decide +kernel)⟩
  · exact ⟨⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
      LoopMove.same (A := plainTable) (u := -1) (v := -1) (c := 0) (a := -1) (by decide) (by decide)
        (by decide +kernel)⟩
  · exact ⟨⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
      LoopMove.same (A := massTable) (u := -1) (v := 1) (c := 0) (a := -1) (by decide) (by decide)
        (by decide +kernel)⟩
  · exact ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩,
      LoopMove.same (A := massTable) (u := -1) (v := 1) (c := 0) (a := -1) (by decide) (by decide)
        (by decide +kernel)⟩

end

end QED.FourLoop.QuenchedLoop.Electron
end
