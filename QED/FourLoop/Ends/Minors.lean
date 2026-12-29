/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.LineBelow
public import QED.DimReg.GaussNumerator
public import QED.DimReg.GaussCert.MapText
import QED.DimReg.GaussCert.LineMinors
import QED.DimReg.GaussCert.NumTerm

/-!
# A finite check for the minors of the lines

* `minorsOk`: the check, for increasing choices of lines;
* `minors_le_one`: **all minors of the lines, and of the lines with one more vector, are at most
  one** in absolute value.
-/

@[expose] public section

open Matrix QED.DimReg QED.DimReg.GaussCert

namespace QED.FourLoop.Ends

noncomputable section

/-- The first `n` components of a list. -/
def cut (n : ℕ) (l : List ℤ) : List ℤ := (List.range n).map fun j => l.getD j 0

/-- The minors of the lines are at most one in absolute value: those of `L` lines, and those of `L`
lines and the vector `w`. Only increasing choices of lines are checked. -/
def minorsOk (S : Sec) (L : ℕ) (w : List ℤ) : Bool :=
  (List.sublistsLen L (List.range S.N)).all fun s =>
    decide ((detL L (s.map fun i => cut L (S.var i).u)).natAbs ≤ 1) &&
    decide ((detL (L + 1) ((s.map fun i => cut (L + 1) (S.var i).u) ++ [cut (L + 1) w])).natAbs ≤ 1)

/-- The executable determinant computes the first-row expansion of a square matrix. -/
private theorem detL_eq_matrix_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    detL n (List.ofFn fun i => List.ofFn (A i)) = A.det := by
  induction n with
  | zero => simp [detL]
  | succ n ih =>
    rw [List.ofFn_succ, detL, det_succ_row_zero, map_range_eq, List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) < (List.ofFn (A 0)).length := by simpa using j.isLt
    have hEntry : (List.ofFn (A 0)).getD (j : ℕ) 0 = A 0 j := by
      rw [List.getD_eq_getElem _ _ hj, List.getElem_ofFn]
    have hMinor :
        (List.ofFn fun i : Fin n => List.ofFn (A i.succ)).map (fun r => r.eraseIdx j) =
          List.ofFn fun i => List.ofFn (A.submatrix Fin.succ j.succAbove i) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => LineCone.eraseIdx_ofFn (A i.succ) j)
    rw [hEntry, hMinor, ih]
    by_cases hZero : A 0 j = 0
    · simp [hZero]
    · by_cases hEven : (j : ℕ) % 2 = 0 <;> simp [hZero, neg_one_pow_eq_ite, Nat.even_iff, hEven]

/-- The two list determinant implementations agree on square lists. -/
private theorem detL_eq_lineCone {n : ℕ} {l : List (List ℤ)} (hl : l.length = n)
    (hRows : ∀ r ∈ l, r.length = n) : detL n l = LineCone.detL n l := by
  obtain ⟨rows, rfl⟩ := exists_ofFn hl
  let A : Matrix (Fin n) (Fin n) ℤ := of fun i j => (rows i).getD j 0
  have hList : List.ofFn rows = List.ofFn fun i => List.ofFn (A i) := by
    refine congrArg List.ofFn (funext fun i => ?_)
    have hi := hRows (rows i) (List.mem_ofFn.2 ⟨i, rfl⟩)
    refine List.ext_getElem (by simpa using hi) fun j hj _ => ?_
    rw [List.getElem_ofFn]
    exact (List.getD_eq_getElem _ _ hj).symm
  rw [hList, detL_eq_matrix_det, LineCone.detL_eq]

/-- An integer absolute-value bound transfers to the real cast. -/
private theorem abs_int_cast_le_one {z : ℤ} (h : z.natAbs ≤ 1) : |(z : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h

/-- The two real minors for a checked sublist satisfy the bounds. -/
private theorem checked_sublist_bounds {S : Sec} {L : ℕ} {w : List ℤ}
    (h : minorsOk S L w = true) {l : List ℕ}
    (hl : l ∈ (List.range S.N).sublistsLen L) :
    |(of fun i => loopVec (toVec L (S.var (tupOf L l i)).u)).det| ≤ 1 ∧
    |(of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ)
      (fun i => toVec L (S.var (tupOf L l i)).u) (toVec L w))).det| ≤ 1 := by
  let V := S.vars.map Var.u
  have hVec (i : ℕ) : vecL V i = (S.var i).u :=
    List.getD_map S.vars (⟨0, 0, [], []⟩ : Var) Var.u
  have hChecks := List.all_eq_true.1 h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hChecks
  have hLen := (List.mem_sublistsLen.1 hl).2
  constructor
  · have hMinor : (minorL L V l).natAbs ≤ 1 := by
      rw [minorL, ← detL_eq_lineCone]
      · simpa only [hVec, rowL, cut] using hChecks.1
      · simpa using hLen
      · simp [rowL]
    simpa only [minorL_eq hLen, hVec] using abs_int_cast_le_one hMinor
  · have hExt : (extL L V w l).natAbs ≤ 1 := by
      rw [extL, ← detL_eq_lineCone]
      · simpa only [hVec, rowL, cut] using hChecks.2
      · simp [hLen]
      · rw [List.forall_mem_append]
        simp [rowL]
    simpa only [extL_eq w hLen, hVec] using abs_int_cast_le_one hExt

/-- Repeated selected indices give two equal rows in each matrix. -/
private theorem repeated_rows_bounds {L N : ℕ} (v : Fin N → Fin (L + 1) → ℝ)
    (w : Fin (L + 1) → ℝ) {s : Fin L → Fin N} (hs : ¬ Function.Injective s) :
    |(of fun i => loopVec (v (s i))).det| ≤ 1 ∧
    |(of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun i => v (s i)) w)).det| ≤ 1 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, s a = s b ∧ a ≠ b := by
    simpa [Function.Injective] using hs
  have hLoop : (of fun i => loopVec (v (s i))).det = 0 :=
    det_zero_of_row_eq hne (congrArg (fun j => loopVec (v j)) hab)
  have hFull :
      (of (Fin.snoc (α := fun _ => Fin (L + 1) → ℝ) (fun i => v (s i)) w)).det = 0 := by
    apply det_zero_of_row_eq (i := a.castSucc) (j := b.castSucc)
      (fun h => hne (Fin.castSucc_injective _ h))
    funext j
    simp only [Matrix.of_apply, Fin.snoc_castSucc, hab]
  simp [hLoop, hFull]

/-- The check gives the bound for all choices of lines. -/
theorem minors_le_one :
  ∀ (P : Prob) (k : ℕ) (w : Var), minorsOk (P.sec k) P.L w.u = true →
    ∀ s : Fin P.L → Fin (P.sec k).N,
      |(of fun j => loopVec (P.vecs k (s j))).det| ≤ 1 ∧
      |(of (Fin.snoc (α := fun _ => Fin (P.L + 1) → ℝ) (fun j => P.vecs k (s j))
        (w.vec P.L))).det| ≤ 1 := by
  classical
  intro P k w h s
  by_cases hs : Function.Injective s
  · have hVal : Function.Injective (fun i => (s i : ℕ)) :=
      fun _ _ hij => hs (Fin.ext hij)
    obtain ⟨l, hl, σ, hPerm⟩ :
        ∃ l ∈ (List.range (P.sec k).N).sublistsLen P.L, ∃ σ : Equiv.Perm (Fin P.L),
          (fun j => (s j : ℕ)) = tupOf P.L l ∘ σ := by
      obtain ⟨hl, hPerm⟩ := exists_mem_sublistsLen s hVal
      exact ⟨_, hl, hPerm⟩
    let rows (j : Fin P.L) := toVec P.L ((P.sec k).var (tupOf P.L l j)).u
    have hRows : (fun j => P.vecs k (s j)) = rows ∘ σ := by
      funext j
      exact congrArg (fun r : ℕ => toVec P.L ((P.sec k).var r).u) (congrFun hPerm j)
    change |(of (loopVec ∘ fun j => P.vecs k (s j))).det| ≤ 1 ∧ _
    rw [hRows, ← Function.comp_assoc, abs_det_comp, abs_det_snoc_comp]
    exact checked_sublist_bounds h hl
  · exact repeated_rows_bounds (P.vecs k) (w.vec P.L) hs

end

end QED.FourLoop.Ends

end
