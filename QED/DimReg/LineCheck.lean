/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussLines
import Mathlib.Data.List.Sublists
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith

/-!
# The check of the signs with integers

A table lists the lines with integers: `D` times the constant, the coefficient of the external
momentum, the loop part, and a mark. The check runs over the sublists of `L + 1` lines. It tests
that the coefficient is not negative, and that it is positive if a marked line has a minor that is
not zero.

* `detL_eq`: the determinant of a list of rows, by expansion;
* `signs_of_check`: **the check gives `Signs`** for all constants that are at least the ones of the
  table, and larger at the lines without a mark that have a positive constant.
-/

@[expose] public section

open Matrix Finset

namespace QED.DimReg.LineCone

/-! ### Determinants of lists -/

/-- The test for `0`. -/
def isZ : ℤ → Bool
  | .ofNat 0 => true
  | _ => false

theorem isZ_eq (z : ℤ) : isZ z = decide (z = 0) := by
  match z with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => exact (decide_eq_false (Int.ofNat_ne_zero.2 n.succ_ne_zero)).symm
  | .negSucc n => exact (decide_eq_false (by simp)).symm

/-- The expansion of a determinant along the first column; `D` is the determinant of the minors,
`pre` are the tails of the rows before. -/
def expandL (D : List (List ℤ) → ℤ) : List (List ℤ) → List (List ℤ) → ℤ
  | _, [] => 0
  | pre, r :: suf =>
    bif isZ (r.headD 0) then -expandL D (pre ++ [r.tail]) suf
    else r.headD 0 * D (pre ++ suf.map List.tail) - expandL D (pre ++ [r.tail]) suf

/-- The determinant of a list of `n` rows. -/
def detL : ℕ → List (List ℤ) → ℤ
  | 0, _ => 1
  | n + 1, l => expandL (detL n) [] l

theorem expandL_eq (D : List (List ℤ) → ℤ) (suf : List (List ℤ)) : ∀ pre, expandL D pre suf =
    ∑ i : Fin suf.length, (-1) ^ (i : ℕ) * suf[i].headD 0 *
      D (pre ++ (suf.map List.tail).eraseIdx i) := by
  induction suf with
  | nil => intro; rfl
  | cons r suf ih =>
    intro pre
    have h1 : expandL D pre (r :: suf) = r.headD 0 * D (pre ++ suf.map List.tail) -
        expandL D (pre ++ [r.tail]) suf := by
      rw [expandL]
      rw [isZ_eq]
      by_cases h : r.headD 0 = 0
      · rw [h]
        simp
      · rw [decide_eq_false h]
        rfl
    rw [h1, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := suf.length) fun i => (-1) ^ (i : ℕ) *
      (r :: suf)[i].headD 0 * D (pre ++ ((r :: suf).map List.tail).eraseIdx i)).symm
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp
    · refine sum_congr rfl fun i _ => ?_
      simp [pow_succ]

theorem eraseIdx_ofFn {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (i : Fin (n + 1)) :
    (List.ofFn f).eraseIdx i = List.ofFn fun k => f (i.succAbove k) := by
  refine List.ext_getElem (by simp [List.length_eraseIdx, Nat.lt_succ_iff.1 i.2]) fun k h1 h2 => ?_
  rw [List.length_ofFn] at h2
  rw [List.getElem_eraseIdx, List.getElem_ofFn]
  split
  · next h =>
      rw [List.getElem_ofFn, Fin.succAbove_of_castSucc_lt i ⟨k, h2⟩ h]
      rfl
  · next h =>
      rw [List.getElem_ofFn, List.getElem_ofFn,
        Fin.succAbove_of_le_castSucc i ⟨k, h2⟩ (not_lt.1 h)]
      rfl

theorem detL_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :
    detL n (List.ofFn fun i => List.ofFn (A i)) = A.det := by
  induction n with
  | zero => simp [detL]
  | succ n ih =>
    rw [detL, expandL_eq, det_succ_column_zero]
    have h1 : (List.ofFn fun i => List.ofFn (A i)).map List.tail =
        List.ofFn fun i => List.ofFn fun j : Fin n => A i j.succ := by
      rw [List.map_ofFn]
      congr 1
      funext i
      simp [List.ofFn_succ]
    rw [h1, ← (finCongr (List.length_ofFn (f := fun i => List.ofFn (A i)))).sum_comp]
    refine sum_congr rfl fun i _ => ?_
    have h2 := ih (A.submatrix (finCongr List.length_ofFn i).succAbove Fin.succ)
    rw [← h2]
    congr 1
    · have h3 : (List.ofFn fun i => List.ofFn (A i))[i] =
          List.ofFn (A (finCongr List.length_ofFn i)) := List.getElem_ofFn _
      have h4 (f : Fin (n + 1) → ℤ) : (List.ofFn f).headD 0 = f 0 := by
        rw [List.ofFn_succ]
        rfl
      exact congrArg (fun z => (-1) ^ (i : ℕ) * z)
        ((congrArg (fun l => List.headD l 0) h3).trans (h4 _))
    · rw [List.nil_append]
      refine congrArg _ ((eraseIdx_ofFn _ (finCongr List.length_ofFn i)).trans ?_)
      rfl

/-! ### The table and the check -/

/-- A line of a table. -/
structure Row where
  /-- The common denominator times the constant. -/
  a : ℤ
  /-- The coefficient of the external momentum. -/
  p : ℤ
  /-- The loop part. -/
  k : List ℤ
  /-- The mark. -/
  s : Bool

/-- The sums over a tuple: `∑ a d ^ 2`, the determinant, and whether a marked line has a minor that
is not zero; `pre` are the loop parts of the lines before. -/
def sums (L : ℕ) : List (List ℤ) → List Row → ℤ × ℤ × Bool
  | _, [] => (0, 0, false)
  | pre, r :: suf =>
    let d := detL L (pre ++ suf.map Row.k)
    let t := sums L (pre ++ [r.k]) suf
    (r.a * (d * d) + t.1, r.p * d - t.2.1, (r.s && !isZ d) || t.2.2)

/-- The check of one tuple. -/
def checkOne (L : ℕ) (D : ℤ) (l : List Row) : Bool :=
  let t := sums L [] l
  let w := t.1 - D * (t.2.1 * t.2.1)
  bif t.2.2 then decide (0 < w) else decide (0 ≤ w)

/-- The check of all sublists of `n` lines; `pre` are the lines that are chosen. -/
def checkAll (L : ℕ) (D : ℤ) : List Row → ℕ → List Row → Bool
  | pre, 0, _ => checkOne L D pre
  | _, _ + 1, [] => true
  | pre, n + 1, r :: l => checkAll L D (pre ++ [r]) n l && checkAll L D pre (n + 1) l

theorem checkAll_spec {L : ℕ} {D : ℤ} {l : List Row} : ∀ {pre : List Row} {n : ℕ},
    checkAll L D pre n l = true → ∀ l', l'.Sublist l → l'.length = n →
      checkOne L D (pre ++ l') = true := by
  induction l with
  | nil =>
    intro pre n h l' hl hn
    rw [List.sublist_nil] at hl
    subst hl
    subst hn
    rw [List.append_nil]
    simpa [checkAll] using h
  | cons r l ih =>
    intro pre n h l' hl hn
    cases n with
    | zero =>
      rw [List.length_eq_zero_iff] at hn
      subst hn
      rw [List.append_nil]
      simpa [checkAll] using h
    | succ n =>
      rw [checkAll, Bool.and_eq_true] at h
      cases hl with
      | cons _ hl => exact ih h.2 l' hl hn
      | cons_cons _ hl =>
        rename_i l'
        have h1 := ih h.1 l' hl (by simpa using hn)
        rwa [List.append_assoc] at h1

variable {L N : ℕ}

/-- The vectors of a table. -/
def rowU (L : ℕ) (T : Fin N → Row) (i : Fin N) : Fin (L + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun j : Fin L => ((T i).k.getD j 0 : ℝ)) ((T i).p : ℝ)

/-- The minor of a tuple as an integer. -/
def minorZ (L : ℕ) (T : Fin N → Row) (b : Fin L → Fin N) : ℤ :=
  detL L (List.ofFn fun k => (T (b k)).k)

theorem minor_rowU (T : Fin N → Row) (hT : ∀ i, (T i).k.length = L) (b : Fin L → Fin N) :
    minor (rowU L T) b = minorZ L T b := by
  have h1 (i : Fin N) : (T i).k = List.ofFn fun j : Fin L => (T i).k.getD j 0 := by
    refine List.ext_getElem (by simp [hT]) fun k h1 h2 => ?_
    rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    rfl
  have h2 : minorZ L T b = (of fun (k : Fin L) (j : Fin L) => (T (b k)).k.getD j 0).det := by
    rw [← detL_eq, minorZ]
    congr 2
    funext k
    exact h1 _
  rw [h2, minor, Int.cast_det]
  congr 1
  ext k j
  simp [loopPart, rowU]

theorem sums_eq (T : Fin N → Row) (M : ℕ) : ∀ (pre : List (List ℤ)) (q : Fin M → Fin N),
    let d (j : Fin M) := detL L (pre ++ (List.ofFn fun k => (T (q k)).k).eraseIdx j)
    sums L pre (List.ofFn fun k => T (q k)) = (∑ j, (T (q j)).a * d j ^ 2,
      ∑ j : Fin M, (-1) ^ (j : ℕ) * (T (q j)).p * d j,
        decide (∃ j, (T (q j)).s = true ∧ d j ≠ 0)) := by
  induction M with
  | zero => intro pre q; simp [sums]
  | succ M ih =>
    intro pre q
    have h1 := ih (pre ++ [(T (q 0)).k]) fun k => q k.succ
    have h2 : (List.ofFn fun k => (T (q k)).k) =
        (T (q 0)).k :: List.ofFn fun k => (T (q k.succ)).k := List.ofFn_succ
    have h3 (j : Fin M) : pre ++ (List.ofFn fun k => (T (q k)).k).eraseIdx (j.succ : Fin _) =
        pre ++ [(T (q 0)).k] ++ (List.ofFn fun k => (T (q k.succ)).k).eraseIdx j := by
      rw [h2]
      simp
    have h4 : pre ++ (List.ofFn fun k => (T (q k)).k).eraseIdx ((0 : Fin (M + 1)) : ℕ) =
        pre ++ List.ofFn fun k => (T (q k.succ)).k := by
      rw [h2]
      simp
    simp only [Fin.sum_univ_succ, Fin.exists_fin_succ, h3, h4]
    rw [List.ofFn_succ, sums]
    simp only [h1, List.map_ofFn]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [sq, Function.comp_def]
    · simp only [Function.comp_def, Fin.val_zero, pow_zero, one_mul, sub_eq_add_neg,
        ← sum_neg_distrib, Fin.val_succ, pow_succ]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    · simp [isZ_eq, Function.comp_def]

theorem isBase_rowU {T : Fin N → Row} (hT : ∀ i, (T i).k.length = L) {b : Fin L → Fin N}
    (h : minorZ L T b ≠ 0) : IsBase (loopPart (rowU L T)) b := by
  rw [isBase_iff, minor_rowU T hT]
  exact_mod_cast h

/-- A certificate for `NonSplit`: for each photon, marked by `ph`, a base, its position there, and
a line that can be put in its place. -/
theorem nonSplit_of_check {T : Fin N → Row} (hT : ∀ i, (T i).k.length = L) {m : Fin N → ℝ}
    (ph : Fin N → Bool)
    (hph : ∀ i, ph i = false → IsHeavy (rowU L T) m i ∨ IsElectron (rowU L T) i)
    (ht : Fin N → ℕ) (c : Fin N → (Fin L → Fin N) × Fin L × Fin N)
    (h : ∀ i, ph i = true → minorZ L T (c i).1 ≠ 0 ∧ (c i).1 (c i).2.1 = i ∧
      minorZ L T (Function.update (c i).1 (c i).2.1 (c i).2.2) ≠ 0 ∧
        (ph (c i).2.2 = false ∨ ht (c i).2.2 < ht i)) :
    NonSplit (loopPart (rowU L T)) (IsHeavy (rowU L T) m) (IsElectron (rowU L T)) := by
  refine NonSplit.of_height ht fun i hi => ?_
  have h1 : ph i = true := by
    by_contra h2
    exact (hph i (Bool.eq_false_iff.2 h2)).elim hi.1 hi.2
  obtain ⟨h2, h3, h4, h5⟩ := h i h1
  exact ⟨_, _, _, isBase_rowU hT h2, h3, isBase_rowU hT h4, h5.imp (hph _) id⟩

/-- A permutation of a tuple permutes the squares of the minors. -/
theorem minor_sq_perm (u : Fin N → Fin (L + 1) → ℝ) (q : Fin (L + 1) → Fin N)
    (σ : Equiv.Perm (Fin (L + 1))) (j : Fin (L + 1)) :
    minor u ((q ∘ σ) ∘ j.succAbove) ^ 2 = minor u (q ∘ (σ j).succAbove) ^ 2 := by
  have h1 (k : Fin L) : ∃ l, (σ j).succAbove l = σ (j.succAbove k) :=
    Fin.exists_succAbove_eq fun h => Fin.succAbove_ne j k (σ.injective h)
  choose τ hτ using h1
  have hinj : Function.Injective τ := fun a b h => by
    have h2 := hτ a
    rw [h, hτ b] at h2
    exact (Fin.succAbove_right_injective (σ.injective h2)).symm
  let e : Equiv.Perm (Fin L) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have h2 : (of fun k => loopPart u (((q ∘ σ) ∘ j.succAbove) k)) =
      (of fun k => loopPart u ((q ∘ (σ j).succAbove) k)).submatrix e id := by
    ext k l
    simp [e, hτ]
  rw [minor, h2, det_permute, mul_pow, minor]
  have h3 : ((Equiv.Perm.sign e : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  rw [h3, one_mul]

theorem coeff_perm (u : Fin N → Fin (L + 1) → ℝ) (m : Fin N → ℝ) (q : Fin (L + 1) → Fin N)
    (σ : Equiv.Perm (Fin (L + 1))) : coeff u m (q ∘ σ) = coeff u m q := by
  have h1 : (of fun k => u ((q ∘ σ) k)).det ^ 2 = (of fun k => u (q k)).det ^ 2 := by
    have h2 : (of fun k => u ((q ∘ σ) k)) = (of fun k => u (q k)).submatrix σ id := rfl
    have h3 : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h2, det_permute, mul_pow, h3, one_mul]
  rw [coeff, coeff, h1]
  congr 1
  simp only [minor_sq_perm]
  exact Equiv.sum_comp σ fun j => m (q j) * minor u (q ∘ j.succAbove) ^ 2

/-- **The check gives the condition on the signs.** The constants `m` are at least the ones of the
table, and larger at each line without a mark and without the external momentum that has a positive
constant. -/
theorem signs_of_check {D : ℤ} (hD : 0 < D) {T : Fin N → Row} (hT : ∀ i, (T i).k.length = L)
    (h : checkAll L D [] (L + 1) (List.ofFn T) = true) {m : Fin N → ℝ}
    (hm : ∀ i, ((T i).a : ℝ) / D ≤ m i)
    (hs : ∀ i, (T i).p = 0 → 0 < m i → (T i).s = true ∨ ((T i).a : ℝ) / D < m i) :
    Signs (rowU L T) m := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  intro q hq
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (L + 1)), StrictMono (q ∘ σ) :=
    ⟨Tuple.sort q, (Tuple.monotone_sort q).strictMono_of_injective
      (hq.comp (Tuple.sort q).injective)⟩
  have hsub : (List.ofFn fun k => T ((q ∘ σ) k)).Sublist (List.ofFn T) := by
    have h1 : (List.ofFn (q ∘ σ)).Sublist (List.finRange N) := by
      refine List.sublist_of_subperm_of_pairwise (r := (· < ·)) ?_ ?_ ?_
      · exact List.subperm_of_subset (List.nodup_ofFn.2 hσ.injective) fun i _ =>
          List.mem_finRange i
      · exact List.pairwise_ofFn.2 fun i j hij => hσ hij
      · exact List.pairwise_lt_finRange N
    have h2 := h1.map T
    rwa [List.map_ofFn, ← List.ofFn_eq_map] at h2
  have h1 := checkAll_spec h _ hsub (by simp)
  rw [List.nil_append, checkOne, sums_eq] at h1
  have hd (j : Fin (L + 1)) :
      ((detL L ([] ++ (List.ofFn fun k => (T ((q ∘ σ) k)).k).eraseIdx j) : ℤ) : ℝ) =
        minor (rowU L T) ((q ∘ σ) ∘ j.succAbove) := by
    rw [minor_rowU T hT, minorZ, List.nil_append, eraseIdx_ofFn]
    rfl
  set d : Fin (L + 1) → ℤ := fun j =>
    detL L ([] ++ (List.ofFn fun k => (T ((q ∘ σ) k)).k).eraseIdx j)
  set A : ℤ := ∑ j, (T ((q ∘ σ) j)).a * d j ^ 2
  set B : ℤ := ∑ j : Fin (L + 1), (-1) ^ (j : ℕ) * (T ((q ∘ σ) j)).p * d j
  have hB : (of fun k => rowU L T ((q ∘ σ) k)).det ^ 2 = (B : ℝ) ^ 2 := by
    have h2 : (of fun k => rowU L T ((q ∘ σ) k)).det = (-1) ^ L * (B : ℝ) := by
      rw [det_eq_sum_minor]
      simp only [B]
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← hd j, pow_add]
      simp only [rowU, Fin.snoc_last, d]
      ring
    rw [h2, mul_pow, ← pow_mul, mul_comm L 2, pow_mul, neg_one_sq, one_pow, one_mul]
  -- the coefficient is the one of the table and a sum of terms that are not negative
  have hw : coeff (rowU L T) m (q ∘ σ) = (A - D * (B * B) : ℤ) / (D : ℝ) +
      ∑ j, (m ((q ∘ σ) j) - ((T ((q ∘ σ) j)).a : ℝ) / D) * (d j : ℝ) ^ 2 := by
    rw [coeff, hB]
    simp only [A, ← hd, d]
    push_cast
    simp only [sub_mul, sum_sub_distrib]
    rw [sub_div, sum_div, mul_div_cancel_left₀ _ hD'.ne']
    simp only [div_mul_eq_mul_div]
    ring
  have hterm (j : Fin (L + 1)) :
      0 ≤ (m ((q ∘ σ) j) - ((T ((q ∘ σ) j)).a : ℝ) / D) * (d j : ℝ) ^ 2 :=
    mul_nonneg (sub_nonneg.2 (hm _)) (sq_nonneg _)
  have hsum := sum_nonneg fun j (_ : j ∈ univ) => hterm j
  have hA : 0 ≤ A - D * (B * B) := by
    cases h2 : decide (∃ j, (T ((q ∘ σ) j)).s = true ∧ d j ≠ 0) <;> rw [h2] at h1
    · simpa using h1
    · exact (show 0 < A - D * (B * B) by simpa using h1).le
  have hA' : (0 : ℝ) ≤ (A - D * (B * B) : ℤ) / (D : ℝ) :=
    div_nonneg (by exact_mod_cast hA) hD'.le
  rw [← coeff_perm _ _ q σ, hw]
  refine ⟨add_nonneg hA' hsum, fun j hj hb => ?_⟩
  have hb' : d (σ.symm j) ≠ 0 := fun h0 => hb (by
    have h2 := minor_sq_perm (rowU L T) q σ (σ.symm j)
    rw [Equiv.apply_symm_apply, ← hd] at h2
    change ((d (σ.symm j) : ℤ) : ℝ) ^ 2 = _ at h2
    rw [h0] at h2
    exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [← h2]; simp))
  have hj' : (q ∘ σ) (σ.symm j) = q j := by simp
  have hp : (T (q j)).p = 0 := by
    have h2 := hj.1
    rw [rowU, Fin.snoc_last] at h2
    exact_mod_cast h2
  rcases hs _ hp hj.2 with h2 | h2
  · have h3 : (∃ j, (T ((q ∘ σ) j)).s = true ∧ d j ≠ 0) := ⟨σ.symm j, by rw [hj']; exact h2, hb'⟩
    rw [decide_eq_true h3] at h1
    have h4 : 0 < A - D * (B * B) := by simpa using h1
    exact add_pos_of_pos_of_nonneg (div_pos (by exact_mod_cast h4) hD') hsum
  · refine add_pos_of_nonneg_of_pos hA' (sum_pos' (fun j _ => hterm j) ⟨σ.symm j, mem_univ _, ?_⟩)
    rw [hj']
    have h3 : (d (σ.symm j) : ℝ) ≠ 0 := by exact_mod_cast hb'
    have := sub_pos.2 h2
    positivity

end QED.DimReg.LineCone

end
