/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FracWord
public import QED.FourLoop.LoopB.LinkShell
public import QED.FourLoop.LoopB.LinkNumer

/-!
# Group IV(b): the values of the words as one linear map

The lines of the three arrangements are among thirteen lines `lineU`. The values of all words are
values of rational functions of the scalar products for these lines.

* `secU`, `shellU`: the thirteen lines, and that all their labels have values;
* `valueU d M`: the values as a linear map;
* `gram_solve`: `gramOf` recovers the scalar products, over any field of characteristic zero;
* `wordValue_eq`, `wordValueX_eq`: the values of the words with the fourteen and with the fifteen
  variables.
-/

@[expose] public section

open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.TwoLoopSESector Matrix
open QED.DimReg.LineCone

namespace QED.FourLoop.LoopB.Link

/-! ### Thirteen lines -/

/-- The photons `0` to `3`, the electrons `4`, `5`, the loop lines `k₃`, `k₀ - k₃`, `k₀ + k₂ - k₃`,
`k₁ - k₃`, `k₁ + k₂ - k₃`, `k₂ - k₃`, and the momentum `k₂` with the loop mass. -/
def secU : Sec := ⟨13, 0, outerVars ++ [
  ⟨0, 1, [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]⟩, ⟨0, 1, [1, 0, 0, -1, 0], [1, 0, 0, -1, 0]⟩,
  ⟨0, 1, [1, 0, 1, -1, 0], [1, 0, 1, -1, 0]⟩, ⟨0, 1, [0, 1, 0, -1, 0], [0, 1, 0, -1, 0]⟩,
  ⟨0, 1, [0, 1, 1, -1, 0], [0, 1, 1, -1, 0]⟩, ⟨0, 1, [0, 0, 1, -1, 0], [0, 0, 1, -1, 0]⟩,
  ⟨0, 1, [0, 0, 1, 0, 0], [0, 0, 1, 0, 0]⟩]⟩

/-- The thirteen lines as a problem. -/
def probU : Prob := ⟨4, -1, 0, [secU]⟩

theorem shellU : probU.Shell 0 0 1 := Prob.shell_of_check (b := [0, 2, 3, 6]) (by decide +kernel)

/-- The momenta of the thirteen lines. -/
def vecU (i : Fin 13) : Fin 5 → ℝ := (secU.var i).vec 4

/-- The constants of the thirteen lines. -/
def massU (M : ℝ) (i : Fin 13) : ℝ := (secU.var i).a + (secU.var i).b * M ^ 2

theorem shell_lines {M : ℝ} (hM : 0 < M) : Frac.Shell vecU (massU M) :=
  ⟨shellU.shell.onShell (sq_nonneg M), shellU.signs_of (by simpa using pow_pos hM 2), shellU.base⟩

/-- **The value of a rational function** of the scalar products with the thirteen lines. -/
noncomputable abbrev valueU (d M : ℝ) : Frac.Fld 4 →ₗ[ℝ] ℂ := Frac.value vecU (massU M) d

/-- The thirteen lines as rational functions. -/
noncomputable abbrev lineU (M : ℝ) (i : Fin 13) : Frac.Fld 4 := Frac.line vecU (massU M) i

/-- The variables of a family as rational functions. -/
noncomputable def varF (S : Sec) (t : ℝ) (h : ℕ) : Frac.Fld 4 :=
  ∑ a : Fin 5, ∑ b : Fin 5, algebraMap ℝ (Frac.Fld 4) (((S.var h).mat a b : ℝ) / 2) * Frac.dot a b +
    algebraMap ℝ (Frac.Fld 4) ((S.var h).a + (S.var h).b * t)

theorem fixExt_one : Frac.FixExt (1 : Matrix (Fin 5) (Fin 5) ℝ) :=
  ⟨fun j => one_apply_ne (Fin.castSucc_lt_last j).ne', by simp⟩

/-- **The values of a family** whose lines are among the thirteen lines. -/
theorem sec_value {d M : ℝ} (hM : 0 < M) (hd : Irr d) (hd0 : 0 < d) (S : Sec) (hS : S.Shell 4)
    (f : Fin S.N ↪ Fin 13) (hf : ∀ i : Fin S.N, S.var i = secU.var (f i)) (b : Fin 4 → Fin S.N)
    (hb : IsBase (loopPart fun i : Fin S.N => (S.var i).vec 4) b) {n : Fin (S.N + S.M) → ℤ}
    (hn : ∀ b ∉ Set.range S.lines, n b = 0) (q : MvPolynomial (Fin (S.N + S.M)) ℝ) :
    (S.form 4 (M ^ 2)).polyVal S.lines d (-1) n q =
      valueU d M (MvPolynomial.aeval (fun h : Fin (S.N + S.M) => varF S (M ^ 2) h) q *
        ∏ i, lineU M (f i) ^ (-n (S.lines i))) := by
  have hu : vecU ∘ f = fun i : Fin S.N => (S.var i).vec 4 := funext fun i => by
    rw [Function.comp_apply, vecU, hf]
  have h := Frac.polyVal_eq_value (E := S.form 4 (M ^ 2)) (g := S.lines) (f := f)
    (Q := (S.form 4 (M ^ 2)).B) (shell_lines hM) hd hd0 fixExt_one
    (by rw [show loopBlock (1 : Matrix (Fin 5) (Fin 5) ℝ) = 1 from
      submatrix_one _ (Fin.castSucc_injective 4)]; simp)
    (S.form_symm 4 _) (by simp)
    (fun i => by rw [hS.form_eq, hf]; rfl) (fun i => by
      change ((S.var i).a + (S.var i).b * M ^ 2 : ℝ) = _
      rw [hf]; rfl) ⟨b, by rw [hu]; exact hb⟩ hn q
  rw [h]
  have hC (r : ℝ) : Frac.toFld 4 (.C r) = algebraMap ℝ (Frac.Fld 4) r :=
    (Frac.toFld 4).commutes r
  have h1 : (fun h => Frac.toFld 4 (Frac.quadP ((S.form 4 (M ^ 2)).B h) +
      MvPolynomial.C ((S.form 4 (M ^ 2)).m h))) = fun h : Fin (S.N + S.M) => varF S (M ^ 2) h := by
    funext h
    rw [map_add, hC, Frac.quadP, map_sum]
    simp only [map_sum, map_mul, hC]
    rfl
  rw [h1]

/-! ### The scalar products -/

section Gram

variable {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]

/-- The fourteen variables for given scalar products. -/
def solveAt (E : Fin 3) (t : R) (G : Fin 5 → Fin 5 → R) : Fin 14 → R :=
  if E = 1 then ![G 0 0, G 0 0 - 2 * G 0 1 + G 1 1, G 1 1, G 2 2, G 0 0 + 2 * G 0 4 + G 4 4 + 1,
    G 1 1 + 2 * G 1 4 + G 4 4 + 1, G 3 3 + t, G 0 0 - 2 * G 0 3 + G 3 3 + t,
    G 0 0 + 2 * G 0 2 - 2 * G 0 3 + G 2 2 - 2 * G 2 3 + G 3 3 + t,
    G 1 1 + 2 * G 1 2 - 2 * G 1 3 + G 2 2 - 2 * G 2 3 + G 3 3 + t,
    G 1 1 - 2 * G 1 3 + G 3 3 + t, G 2 4, G 3 4, G 0 2] else
    ![G 0 0, G 0 0 - 2 * G 0 1 + G 1 1, G 1 1, G 2 2, G 0 0 + 2 * G 0 4 + G 4 4 + 1,
    G 1 1 + 2 * G 1 4 + G 4 4 + 1, G 3 3 + t, G 2 2 - 2 * G 2 3 + G 3 3 + t,
    G 0 0 + 2 * G 0 2 - 2 * G 0 3 + G 2 2 - 2 * G 2 3 + G 3 3 + t,
    G 0 0 - 2 * G 0 3 + G 3 3 + t, G 1 1 - 2 * G 1 3 + G 3 3 + t, G 2 4, G 3 4, G 1 2]

theorem gram_solve_one (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) : gramOf 1 M (solveAt 1 (algebraMap ℝ R (M ^ 2)) G) = G := by
  have s1 := hG 1 0
  have s2 := hG 2 0
  have s3 := hG 3 0
  have s4 := hG 4 0
  have s5 := hG 2 1
  have s6 := hG 3 1
  have s7 := hG 4 1
  have s8 := hG 3 2
  have s9 := hG 4 2
  have s0 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  generalize ht : algebraMap ℝ R (M ^ 2) = t
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [gramOf, solveAt, ht, h2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s0, h4] <;> ring

theorem gram_solve_ne {E : Fin 3} (hE : E ≠ 1) (M : ℝ) {G : Fin 5 → Fin 5 → R}
    (hG : ∀ a b, G a b = G b a) (h4 : G 4 4 = -1) :
    gramOf E M (solveAt E (algebraMap ℝ R (M ^ 2)) G) = G := by
  have s1 := hG 1 0
  have s2 := hG 2 0
  have s3 := hG 3 0
  have s4 := hG 4 0
  have s5 := hG 2 1
  have s6 := hG 3 1
  have s7 := hG 4 1
  have s8 := hG 3 2
  have s9 := hG 4 2
  have s0 := hG 4 3
  have h2 : algebraMap ℝ R 2 = 2 := map_ofNat _ 2
  generalize ht : algebraMap ℝ R (M ^ 2) = t
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [gramOf, solveAt, hE, ht, h2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s0, h4] <;> ring

/-- **The scalar products are recovered from the variables**, if `p² = -1`. -/
theorem gram_solve (E : Fin 3) (M : ℝ) {G : Fin 5 → Fin 5 → R} (hG : ∀ a b, G a b = G b a)
    (h4 : G 4 4 = -1) : gramOf E M (solveAt E (algebraMap ℝ R (M ^ 2)) G) = G := by
  by_cases hE : E = 1
  · subst hE; exact gram_solve_one M hG h4
  · exact gram_solve_ne hE M hG h4

end Gram

instance : CharZero (Frac.Fld 4) := ⟨fun a b h => by
  rw [← map_natCast (algebraMap ℝ (Frac.Fld 4)), ← map_natCast (algebraMap ℝ (Frac.Fld 4))] at h
  exact Nat.cast_injective ((algebraMap ℝ (Frac.Fld 4)).injective h)⟩

theorem varF_skip (E : Fin 3) (M : ℝ) (h : Fin 14) : varF (secX E) (M ^ 2) (skip h) =
    solveAt E (algebraMap ℝ _ (M ^ 2)) Frac.dot h := by
  have hG := Frac.dot_comm (L := 4)
  have h2 : algebraMap ℝ (Frac.Fld 4) 2 = 2 := map_ofNat _ 2
  have s1 := hG 1 0
  have s2 := hG 2 0
  have s3 := hG 3 0
  have s4 := hG 4 0
  have s5 := hG 2 1
  have s6 := hG 3 1
  have s7 := hG 4 1
  have s8 := hG 3 2
  have s9 := hG 4 2
  have s0 := hG 4 3
  fin_cases E <;> fin_cases h <;>
    simp [varF, solveAt, skip, secX, outerVars, loopVars, loopVars₀, loopVars₁, numVars, Sec.var,
      Var.mat, Fin.sum_univ_five, Fin.succAbove, h2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s0] <;>
    ring

theorem sec_var (E : Fin 3) (h : Fin 14) : (sec E).var h = (secX E).var (skip h) := by
  fin_cases E <;> fin_cases h <;> rfl

/-- The gram matrix of the variables of the family without the additional line. -/
theorem gram_sec (E : Fin 3) (M : ℝ) :
    gramOf E M (fun h : Fin 14 => varF (sec E) (M ^ 2) h) = Frac.dot (L := 4) := by
  rw [show (fun h : Fin 14 => varF (sec E) (M ^ 2) h) =
    solveAt E (algebraMap ℝ _ (M ^ 2)) Frac.dot from funext fun h => by
      rw [← varF_skip, varF, varF, sec_var]]
  exact gram_solve E M Frac.dot_comm Frac.dot_last

/-- The numerator of a word at the scalar products. -/
theorem aeval_numer_fld {K : ℕ} (E : Fin 3) (w : Fin 27) (d M : ℝ) (X : Fin K → Frac.Fld 4)
    (j : Fin 14 → Fin K) (hX : gramOf E M (fun h => X (j h)) = Frac.dot (L := 4))
    (s : List (Factor Mom)) :
    MvPolynomial.aeval X (numer E w (.C d) (.C M) (gramOf E M fun h => MvPolynomial.X (j h)) s) =
      numer E w (algebraMap ℝ _ d) (algebraMap ℝ _ M) (Frac.dot (L := 4)) s := by
  have h := map_numer (MvPolynomial.aeval (R := ℝ) X).toRingHom E w (.C d)
    (.C M) (gramOf E M fun h => MvPolynomial.X (j h)) s
  have h1 : (fun a b => MvPolynomial.aeval (R := ℝ) X
      (gramOf E M (fun h => MvPolynomial.X (j h)) a b)) = Frac.dot (L := 4) := by
    rw [← hX]
    funext a b
    rw [map_gramOf]
    simp only [MvPolynomial.aeval_X]
  refine h.trans ?_
  change numer E w (MvPolynomial.aeval _ (.C d)) (MvPolynomial.aeval _ (.C M))
    (fun a b => MvPolynomial.aeval _ _) s = _
  rw [h1, MvPolynomial.aeval_C, MvPolynomial.aeval_C]

/-! ### The words -/

/-- The lines of the arrangement `E` among the thirteen lines. -/
def toU (E : Fin 3) : Fin 11 ↪ Fin 13 :=
  ⟨if E = 1 then ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9] else ![0, 1, 2, 3, 4, 5, 6, 11, 8, 7, 9], by
    revert E; decide⟩

/-- The same with the additional line. -/
def toUX (E : Fin 3) : Fin 12 ↪ Fin 13 :=
  ⟨if E = 1 then ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9, 12] else
    ![0, 1, 2, 3, 4, 5, 6, 11, 8, 7, 9, 12], by revert E; decide⟩

theorem sec_toU (E : Fin 3) (i : Fin 11) : (sec E).var i = secU.var (toU E i) := by
  fin_cases E <;> fin_cases i <;> rfl

theorem secX_toUX (E : Fin 3) (i : Fin 12) : (secX E).var i = secU.var (toUX E i) := by
  fin_cases E <;> fin_cases i <;> rfl

theorem shell_sec (E : Fin 3) : (sec E).Shell 4 := ⟨by revert E; decide, by revert E; decide⟩

theorem shell_secX (E : Fin 3) : (secX E).Shell 4 := ⟨by revert E; decide, by revert E; decide⟩

theorem base_sec (E : Fin 3) :
    IsBase (loopPart fun i : Fin 11 => ((sec E).var i).vec 4) ![0, 2, 3, 6] := by
  rw [IsBase, det_succ_row_zero]
  fin_cases E <;> simp [Matrix.det_fin_three, Fin.sum_univ_four, loopPart, Var.vec, Sec.var, sec,
    outerVars, loopVars, loopVars₀, loopVars₁, Fin.succAbove]

theorem base_secX (E : Fin 3) :
    IsBase (loopPart fun i : Fin 12 => ((secX E).var i).vec 4) ![0, 2, 3, 6] := by
  rw [IsBase, det_succ_row_zero]
  fin_cases E <;> simp [Matrix.det_fin_three, Fin.sum_univ_four, loopPart, Var.vec, Sec.var, secX,
    outerVars, loopVars, loopVars₀, loopVars₁, Fin.succAbove]

section Words

variable {d M : ℝ} (hM : 0 < M) (hd : Irr d) (hd0 : 0 < d) (E : Fin 3) (w : Fin 27)
  (s : List (Factor Mom))

include hM hd hd0

/-- **The value of a word** with the fourteen variables. -/
theorem wordValue_eq {n : Fin 14 → ℕ} (hn : ∀ h : Fin 14, 11 ≤ h.val → n h = 0) :
    wordValue E w d M n s = valueU d M
      (numer E w (algebraMap ℝ _ d) (algebraMap ℝ _ M) (Frac.dot (L := 4)) s *
        ∏ i : Fin 11, lineU M (toU E i) ^ (-(n (lines i) : ℤ))) := by
  have h := sec_value hM hd hd0 (sec E) (shell_sec E) (toU E) (sec_toU E) _ (base_sec E)
    (n := fun h => (n h : ℤ)) (fun b hb => by
      rw [hn b (by
        by_contra h1
        exact hb ⟨⟨b.val, Nat.lt_of_not_le h1⟩, rfl⟩)]
      rfl) (numer E w (.C d) (.C M) (gramOf E M MvPolynomial.X) s)
  exact h.trans (congrArg _ (congrArg₂ _ (aeval_numer_fld E w d M _ id (gram_sec E M) s) rfl))

/-- **The value of a word** with the fifteen variables. -/
theorem wordValueX_eq {n : Fin 15 → ℕ} (hn : ∀ h : Fin 15, 12 ≤ h.val → n h = 0) :
    wordValueX E w d M n s = valueU d M
      (numer E w (algebraMap ℝ _ d) (algebraMap ℝ _ M) (Frac.dot (L := 4)) s *
        ∏ i : Fin 12, lineU M (toUX E i) ^ (-(n (linesX i) : ℤ))) := by
  have h := sec_value hM hd hd0 (secX E) (shell_secX E) (toUX E) (secX_toUX E) _
    (base_secX E) (n := fun h => (n h : ℤ)) (fun b hb => by
      rw [hn b (by
        by_contra h1
        exact hb ⟨⟨b.val, Nat.lt_of_not_le h1⟩, rfl⟩)]
      rfl) (numer E w (.C d) (.C M) (gramOf E M fun h => MvPolynomial.X (skip h)) s)
  refine h.trans (congrArg _ (congrArg₂ _ (aeval_numer_fld E w d M _ skip ?_ s) rfl))
  rw [show (fun h : Fin 14 => varF (secX E) (M ^ 2) (skip h)) = _ from
    funext fun h => varF_skip E M h]
  exact gram_solve E M Frac.dot_comm Frac.dot_last

end Words

end QED.FourLoop.LoopB.Link

end
