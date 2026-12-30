/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Build478.CutRowsSound

/-! # Soundness of the ordered merge in the sparse coefficient tests -/

@[expose] public section

namespace QED.FourLoop.GroupV.CutRows

open Polynomial Finset Filter Topology
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg QED.FourLoop.GroupV.Rows
open QED.FourLoop.Ends (theta)

noncomputable section

variable {N : ℕ}

/-- The ordered sparse list and its lookup function agree below `N`. -/
theorem sparseShapeTest_sound {q : List (ℕ × FracPoly)} {get : ℕ → FracPoly}
    (h : sparseShapeTest N q get = true) :
    Increasing q ∧ (∀ e ∈ q, e.1 < N) ∧
      (∀ j : Fin N, get j = (findEntry j q).getD FracPoly.zero) := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hincr, hlt⟩ := increasing_of_test h1
  exact ⟨hincr, fun e he => (hlt e he).2,
    fun j => of_decide_eq_true (List.all_eq_true.mp h2 j.val (List.mem_range.mpr j.isLt))⟩


/-- The sparse entries are obtained by removing the zeros from the dense lookup. -/
def sparseShapeFast (N : ℕ) (qs : List (ℕ × FracPoly)) (get : ℕ → FracPoly) : Bool :=
  increasingTest N qs 0 && decide (qs = (List.range N).filterMap fun j =>
    if get j = FracPoly.zero then none else some (j, get j))

private theorem find_filtered (get : ℕ → FracPoly) (j : ℕ) (l : List ℕ) :
    findEntry j (l.filterMap fun i => if get i = FracPoly.zero then none else some (i, get i)) =
      if j ∈ l then (if get j = FracPoly.zero then none else some (get j)) else none := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hz : get i = FracPoly.zero
    · by_cases hij : i = j
      · subst i; simp [hz, ih]
      · simp [hz, Ne.symm hij, ih]
    · by_cases hij : i = j
      · subst i; simp [hz, findEntry_cons]
      · simp [hz, hij, Ne.symm hij, findEntry_cons, ih]

/-- The fast sparse-list comparison implies the ordinary sparse shape check. -/
theorem sparseShapeFast_sound {qs : List (ℕ × FracPoly)} {get : ℕ → FracPoly}
    (h : sparseShapeFast N qs get = true) : sparseShapeTest N qs get = true := by
  obtain ⟨hi, he⟩ := (Bool.and_eq_true _ _).mp h
  have he' := of_decide_eq_true he
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨hi, List.all_eq_true.mpr fun j hj => decide_eq_true ?_⟩
  rw [he', find_filtered, ite_eq_left hj]
  split_ifs with hz <;> simp [hz, FracPoly.zero]

/-- The merged quotient products equal the sum over all input functions. -/
theorem fold_terms {qs : List (ℕ × FracPoly)} {q : ℕ → FracPoly} {col : Col}
    (hq : sparseShapeTest N qs q = true) (hc : incr col.ent 0 = true) :
    termSum (foldMatching (fun p e acc => (p, e.getD 0 []) :: acc) [] qs col.ent) =
      ∑ j : Fin N, (q j).poly * intPoly (entL j col.ent) := by
  obtain ⟨hinc, hb, hqeq⟩ := sparseShapeTest_sound hq
  apply Polynomial.eq_of_infinite_eval_eq
  have hall : ∀ t : ℝ, (termSum (foldMatching (fun p e acc => (p, e.getD 0 []) :: acc)
      [] qs col.ent)).eval t = (∑ j : Fin N, (q j).poly * intPoly (entL j col.ent)).eval t := by
    intro t
    have key := value_foldMatching (μ := fun l : List Term => (termSum l).eval t)
      (F := fun p e acc => (p, e.getD 0 []) :: acc)
      (v := fun p e => p.poly.eval t * evp (e.getD 0 []) t)
      (fun p e c => by simp [termSum, eval_intPoly]) [] hinc (increasing_of_incr hc)
    have hfold (e : ℕ × FracPoly) : (findEntry e.1 col.ent).elim 0
        (fun ps => e.2.poly.eval t * evp (ps.getD 0 []) t) =
          evp (entL e.1 col.ent) t * e.2.poly.eval t := by
      rw [← findEntry_entL e.1 t (e.2.poly.eval t) col.ent]
      cases findEntry e.1 col.ent <;> simp [mul_comm]
    rw [key, List.map_congr_left (fun e _ => hfold e)]
    simp only [termSum, List.map_nil, List.sum_nil, eval_zero, add_zero, eval_finsetSum, eval_mul,
      eval_intPoly]
    rw [← sum_findEntry (fun j p => evp (entL j col.ent) t * p.poly.eval t) hinc hb]
    refine sum_congr rfl fun j _ => ?_
    rw [hqeq j]
    cases findEntry j.val qs <;> simp [FracPoly.zero, FracPoly.poly, mul_comm]
  have hset : {t : ℝ | (termSum (foldMatching (fun p e acc => (p, e.getD 0 []) :: acc)
      [] qs col.ent)).eval t = (∑ j : Fin N, (q j).poly * intPoly (entL j col.ent)).eval t} =
      Set.univ := Set.eq_univ_of_forall hall
  rw [hset]
  exact Set.infinite_univ

/-- The packed or coefficient congruence for a sparse row implies the full output congruence. -/
theorem sparseTermSound {K s d sh : ℕ} {r q rnew : ℕ → FracPoly}
    {qs : List (ℕ × FracPoly)} {col : Col} {l : ℕ}
    (h : X^K ∣ termSum (sparseTerms s d sh r rnew qs col l))
    (hq : sparseShapeTest N qs q = true) (hc : incr col.ent 0 = true) :
    X^K ∣ X^d * (X * derivative (r l).poly - C (s : ℝ) * (r l).poly) +
      ∑ j : Fin N, (q j).poly * intPoly (entL j col.ent) - X^sh * (rnew l).poly := by
  have hs := fold_terms (col := col) hq hc
  change X^K ∣ (FracPoly.mk (r l).den (eulerShift s (r l).num)).poly * intPoly (shiftL d [1]) +
    ((rnew l).poly * intPoly (shiftL sh [-1]) +
      termSum (foldMatching (fun p e acc => (p, e.getD 0 []) :: acc) [] qs col.ent)) at h
  rw [hs, frac_euler, intPoly_shift, intPoly_shift, intPoly_one, intPoly_neg_one] at h
  convert h using 1
  ring

/-- A complete ordered sparse check implies the general Laurent step. -/
theorem checked_sparse_step {H : ℝ → Fin N → ℝ} {Y : ℝ → ℝ} {s snew p d sh M Mnew : ℕ}
    {lookup : ℕ → Col} {v common : ℕ → ℕ} {R q Rnew : ℕ → FracPoly}
    {qs : List (ℕ × FracPoly)}
    (hrep : Rep H Y s (s+M) (fun j => (R j).poly))
    (hH : ∀ t, 0 < t → ∀ j, DifferentiableAt ℝ (fun x => H x j) t)
    (hY : ∀ t, 0 < t → DifferentiableAt ℝ Y t)
    (hsys : ∀ t, 0 < t → ∀ j : Fin N, (E lookup j).eval t * deriv (fun x => H x j) t =
      ∑ l : Fin N, (m lookup j l).eval t * H t l)
    (htest : ∀ j : Fin N, leadTest p (v j) ((lookup j).e.getD 0 []) = true)
    (hinc : ∀ j : Fin N, incr (lookup j).ent 0 = true)
    (hd : d ≤ p) (hsh : snew+sh = s+d) (hM : Mnew+p ≤ M)
    (hq : sparseShapeTest N qs q = true)
    (hcheck : sparseStepRange (s+d+Mnew) s d sh v R q Rnew qs common lookup 0 N = true) :
    Rep H (theta Y) snew (snew+Mnew) (fun j => (Rnew j).poly) := by
  have get (j : Fin N) := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp hcheck j.val (by simp [← List.range_eq_range']))
  refine shifted_step hrep hH hY (system_sound htest hsys)
    (fun j => (leadTest_sound (htest j)).2.2) (fun j => (leadTest_sound (htest j)).2.1)
    (fun j => (leadTest_sound (htest j)).1) hd hsh hM
    (fun j => quotientTest_sound (get j).1) (fun l => ?_)
  exact sparseTermSound (sumTest_sound (get l).2) hq (hinc l)

end

end QED.FourLoop.GroupV.CutRows
