/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.TwoLoopBridgeSchwingerProj
public import QED.DimReg.ThreeLoopSym
import QED.DimReg.ThreeLoopPoly
import QED.DimReg.LPCont
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The two homogeneous polynomials of the set (d) family

The degree-three and degree-four parts of the certified literal polynomial give
the first and second Symanzik polynomials, respectively. Both stay positive at
the last-coordinate face with the other coordinates positive.
-/

public section

open Complex Set MvPolynomial
open QED.DimReg.ThreeLoop (lpPoly lpPolyLit lpPoly_eq_lit)
open QED.DimReg.Sector

namespace QED.DimReg.LPLift

private def setDTermDegree (t : List ℕ × ℕ) : ℕ :=
  ∑ i : Fin 9, t.1.getD i 0

/-- The homogeneous split of the certified set (d) Lee–Pomeransky polynomial. -/
noncomputable def setDProjectiveFamily : FeynmanFamily 9 :=
  ⟨3, NPoly.toMv (lpPolyLit.filter fun t => setDTermDegree t == 3),
    NPoly.toMv (lpPolyLit.filter fun t => setDTermDegree t == 4)⟩

theorem setDProjectiveFamily_loops : setDProjectiveFamily.loops = 3 := by
  unfold setDProjectiveFamily
  rfl

private theorem toMv_homogeneous_of_terms (l : NPoly) (n : ℕ)
    (h : ∀ t ∈ l, setDTermDegree t = n) :
    (l.toMv (N := 9)).IsHomogeneous n := by
  induction l with
  | nil => exact isHomogeneous_zero _ _ _
  | cons t l ih =>
    change (C (t.2 : ℝ) * (∏ i : Fin 9, X i ^ t.1.getD i 0)  + NPoly.toMv l).IsHomogeneous n
    have hh := IsHomogeneous.prod Finset.univ
      (fun i : Fin 9 => (X i : MvPolynomial (Fin 9) ℝ) ^ t.1.getD i 0)
      (fun i => t.1.getD i 0) (fun i _ => by
        simpa only [one_mul] using (isHomogeneous_X (R := ℝ) i).pow (t.1.getD i 0))
    have ht : (∑ i : Fin 9, t.1.getD i 0) = n := h t List.mem_cons_self
    rw [ht] at hh
    exact (hh.C_mul _).add (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- The two pieces have the degrees required by the radial integration. -/
theorem setDProjectiveFamily_homogeneous : setDProjectiveFamily.IsHomogeneous := by
  unfold setDProjectiveFamily FeynmanFamily.IsHomogeneous
  constructor <;> apply toMv_homogeneous_of_terms <;> intro t ht <;>
    exact beq_iff_eq.mp (List.mem_filter.mp ht).2

private theorem setD_filter_perm :
    List.Perm ((lpPolyLit.filter fun t => setDTermDegree t == 3) ++
      (lpPolyLit.filter fun t => setDTermDegree t == 4)) lpPolyLit := by
  have he : lpPolyLit.filter (fun t => !(setDTermDegree t == 3)) =
      lpPolyLit.filter (fun t => setDTermDegree t == 4) := by
    decide +kernel
  rw [← he]
  exact List.filter_append_perm _ _

/-- The sum of the pieces is the polynomial already used by the sector development. -/
theorem setDProjectiveFamily_lpPoly (x : Fin 9 → ℝ) :
    setDProjectiveFamily.lpPoly x = lpPoly.eval x := by
  rw [FeynmanFamily.lpPoly, map_add]
  unfold setDProjectiveFamily
  change eval x (NPoly.toMv _) + eval x (NPoly.toMv _) = _
  rw [NPoly.eval_toMv, NPoly.eval_toMv, lpPoly_eq_lit]
  simpa only [NPoly.eval, List.map_append, List.sum_append] using
    (setD_filter_perm.map (fun t : List ℕ × ℕ => (t.2 : ℝ) * mono t.1 x)).sum_eq

private theorem eval_pos_snoc_of_term {l : NPoly} {t : List ℕ × ℕ} (ht : t ∈ l)
    (hc : 0 < t.2) (h8 : t.1.getD 8 0 = 0)
    {w : Fin 8 → ℝ} (hw : w ∈ posOrthant 8) {s : ℝ} (hs : 0 ≤ s) :
    0 < l.eval (Fin.snoc w s) := by
  have hw' := mem_posOrthant.mp hw
  have hy : ∀ i : Fin 9, 0 ≤ (Fin.snoc w s : Fin 9 → ℝ) i := by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [Fin.snoc_last] using hs
    · simpa only [Fin.snoc_castSucc] using (hw' i).le
  have htpos : 0 < (t.2 : ℝ) * mono t.1 (Fin.snoc w s) := by
    refine mul_pos (by exact_mod_cast hc) ?_
    rw [mono, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    change 0 < (∏ i : Fin 8, w i ^ t.1.getD (Fin.castSucc i).val 0) * s ^ t.1.getD 8 0
    rw [h8, pow_zero, mul_one]
    exact Finset.prod_pos fun i _ => pow_pos (hw' i) _
  refine htpos.trans_le (List.single_le_sum (fun y hy' => ?_) _
    (List.mem_map.mpr ⟨t, ht, rfl⟩))
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hy'
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hy i) _)

/-- The first polynomial is positive up to the last-coordinate face. -/
theorem setDProjectiveFamily_U_pos_snoc {w : Fin 8 → ℝ} (hw : w ∈ posOrthant 8)
    {s : ℝ} (hs : 0 ≤ s) : 0 < eval (Fin.snoc w s) setDProjectiveFamily.U := by
  unfold setDProjectiveFamily
  change 0 < eval _ (NPoly.toMv _)
  rw [NPoly.eval_toMv]
  exact eval_pos_snoc_of_term (t := ([0, 0, 0, 0, 0, 1, 1, 1, 0], 1))
    (by decide +kernel) Nat.one_pos rfl hw hs

/-- The second polynomial is positive up to the last-coordinate face. -/
theorem setDProjectiveFamily_F_pos_snoc {w : Fin 8 → ℝ} (hw : w ∈ posOrthant 8)
    {s : ℝ} (hs : 0 ≤ s) : 0 < eval (Fin.snoc w s) setDProjectiveFamily.F := by
  unfold setDProjectiveFamily
  change 0 < eval _ (NPoly.toMv _)
  rw [NPoly.eval_toMv]
  exact eval_pos_snoc_of_term (t := ([0, 0, 0, 0, 0, 1, 1, 2, 0], 1))
    (by decide +kernel) Nat.one_pos rfl hw hs

theorem setDProjectiveFamily_U_pos {x : Fin 9 → ℝ} (hx : x ∈ posOrthant 9) :
    0 < eval x setDProjectiveFamily.U := by
  rw [← Fin.snoc_init_self x]
  exact setDProjectiveFamily_U_pos_snoc
    (mem_posOrthant.mpr fun i => mem_posOrthant.mp hx (Fin.castSucc i)) (mem_posOrthant.mp hx _).le

theorem setDProjectiveFamily_F_pos {x : Fin 9 → ℝ} (hx : x ∈ posOrthant 9) :
    0 < eval x setDProjectiveFamily.F := by
  rw [← Fin.snoc_init_self x]
  exact setDProjectiveFamily_F_pos_snoc
    (mem_posOrthant.mpr fun i => mem_posOrthant.mp hx (Fin.castSucc i)) (mem_posOrthant.mp hx _).le

end QED.DimReg.LPLift
