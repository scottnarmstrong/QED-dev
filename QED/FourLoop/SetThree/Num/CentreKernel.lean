/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreKernelData
public import QED.FourLoop.SetThree.Num.CentrePanel
public import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The admitted solutions near `T = 4` as combinations of `26` columns

The `26` columns are vectors of polynomials with the tests `Column`. The columns `0, ..., 23` have
values at `T = 4` that span the kernel of the residue; the column `24` is zero there up to the
vertex; the coefficient of the column `25` is `1`.

* `head`: the value of a polynomial at `0`.
* `StartTest`: the finite tests of the values at `T = 4`. The matrix of the values of the `24`
  columns at the entries `freeCols` has an inverse modulo a prime number.
* `exists_columns`: an admitted solution is a combination of the columns with real coefficients.
-/

@[expose] public section

open Filter Topology Matrix Asymptotics
open QED.Quadrature QED.Quadrature.ComplexPanel QED.Quadrature.Residual

namespace QED.FourLoop.SetThree.Num.Final

/-- The value at `0` of a polynomial in pieces. -/
def head : Stair → ℤ
  | [] => 0
  | c :: l => if 0 < c.2.len then coef c.1 c.2 0 else head l

theorem head_eq : ∀ l : Stair, (spoly l).coeff 0 = head l
  | [] => by simp [spoly, head]
  | c :: l => by
    rw [spoly_cons, Polynomial.coeff_add, coeff_poly, Polynomial.coeff_X_pow_mul', head]
    rcases Nat.eq_zero_or_pos c.2.len with h | h
    · rw [h]; simp [head_eq l]
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), add_zero]

/-- The value of the function `i` at `z = 0`, times the scale. -/
def headAt (P : Panel) (i : ℕ) : ℤ := head (P.sol.getD i ([], [])).1

/-- The value at `0` of a function of a column. -/
theorem Column.fnC_zero {m : ℕ} {P : Panel} {w n k : ℕ} {E : List ℕ} (h : Column m P w n k E)
    (i : ℕ) : P.fnC i 0 = headAt P i / 2 ^ P.p := by
  have h1 : (P.sol.getD i ([], [])).2 = [] := by
    rw [List.getD_eq_getElem?_getD]
    rcases h2 : P.sol[i]? with _ | s
    · rfl
    · exact List.isEmpty_iff.1 (List.all_eq_true.1 h.real s (List.mem_of_getElem? h2))
  rw [Panel.fnC, evC, solP, h1, show spoly [] = 0 from rfl, map_zero, zero_mul, add_zero, headAt,
    ← head_eq, Polynomial.aeval_def, Polynomial.eval₂_at_zero]
  simp

/-- **The finite tests of the values at `T = 4`**: the matrix `A` has the inverse `B` modulo `p`. -/
structure StartTest (P : ℕ → Panel) (p : ℕ) (A B : List (List ℤ)) : Prop where
  value : ∀ c < 24, ∀ s < 24,
    (headAt (P c) (freeCols.getD s 0 + 1) - (A.getD s []).getD c 0) % p = 0
  inverse : ∀ s < 24, ∀ t < 24, (∑ c ∈ Finset.range 24, (A.getD s []).getD c 0 *
    (B.getD c []).getD t 0) % p = if s = t then 1 else 0
  zero : ∀ i < 49, headAt (P 24) (i + 1) = 0
  vertex : headAt (P 24) 0 ≠ 0

/-- A vector in the kernel of the residue whose entries in `freeCols` are zero is zero. -/
theorem kernel_eq_zero {v : Fin 49 → ℂ} (h : (numer 3).map (Int.cast : ℤ → ℂ) *ᵥ v = 0)
    (h0 : ∀ s < 24, ∀ hs : freeCols.getD s 0 < 49, v ⟨freeCols.getD s 0, hs⟩ = 0) : v = 0 := by
  -- the residue, multiplied by an integer
  have h1 : (ListMatrix.mat 49 resFour).map (Int.cast : ℤ → ℂ) *ᵥ v = 0 := by
    funext i
    have h2 : (denom 3 (i + 1) : ℂ) ≠ 0 := by
      exact_mod_cast denom_ne (l := 3) (by norm_num) (by omega)
    have h3 := congrFun h i
    simp only [mulVec, dotProduct, map_apply, Pi.zero_apply] at h3 ⊢
    have h4 : (denom 3 (i + 1) : ℂ) * ∑ j, ((ListMatrix.mat 49 resFour i j : ℤ) : ℂ) * v j =
        25564363440 * ∑ j, ((numer 3 i j : ℤ) : ℂ) * v j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h5 : (((resFour.getD i []).getD j 0 * denom 3 (i + 1) : ℤ) : ℂ) =
          ((25564363440 * numer 3 i j : ℤ) : ℂ) := congrArg _ (resFour_row i i.2 j j.2)
      push_cast at h5
      rw [← mul_assoc, ← mul_assoc, ← h5]
      change _ * (((resFour.getD i []).getD j 0 : ℤ) : ℂ) * _ = _
      ring
    rw [h3, mul_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left h2
  have h2 (r : ℕ) (hr : r < 25) : v ⟨pivCols.getD r 0, pivCols_lt r hr⟩ = 0 := by
    obtain ⟨hd, he⟩ := elim_row r hr
    have h3 : (fun j => ((ListMatrix.vec 49 (elim.getD r []) j : ℤ) : ℂ)) ⬝ᵥ
        ((ListMatrix.mat 49 resFour).map (Int.cast : ℤ → ℂ) *ᵥ v) = 0 := by
      rw [h1, dotProduct_zero]
    rw [dotProduct_mulVec] at h3
    have h4 : (fun j => ((ListMatrix.vec 49 (elim.getD r []) j : ℤ) : ℂ)) ᵥ*
        (ListMatrix.mat 49 resFour).map (Int.cast : ℤ → ℂ) = fun j : Fin 49 =>
          (((ListMatrix.rowMul (elim.getD r []) resFour).getD j 0 : ℤ) : ℂ) := by
      funext j
      have h5 := congrFun (ListMatrix.vec_rowMul (n := 49) (M := resFour) (by decide)
        (elim.getD r [])) j
      change (ListMatrix.rowMul (elim.getD r []) resFour).getD j 0 = _ at h5
      rw [h5]
      simp [vecMul, dotProduct]
    rw [h4, dotProduct, Finset.sum_eq_single ⟨pivCols.getD r 0, pivCols_lt r hr⟩] at h3
    · have h5 := he r hr
      rw [ite_eq_left rfl] at h5
      simp only [h5] at h3
      exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast hd)
    · intro j _ hj
      rcases cols_cover j j.2 with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
      · have h5 := he s hs
        rw [ite_eq_right (fun h6 => hj (Fin.ext (by rw [← hs', h6]))), hs'] at h5
        rw [h5, Int.cast_zero, zero_mul]
      · have h5 := h0 s hs (freeCols_lt s hs)
        have h6 : (⟨freeCols.getD s 0, freeCols_lt s hs⟩ : Fin 49) = j := Fin.ext hs'
        rw [← h6, h5, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  funext j
  rcases cols_cover j j.2 with ⟨s, hs, hs'⟩ | ⟨s, hs, hs'⟩
  · have h6 : (⟨pivCols.getD s 0, pivCols_lt s hs⟩ : Fin 49) = j := Fin.ext hs'
    rw [← h6]; exact h2 s hs
  · have h6 : (⟨freeCols.getD s 0, freeCols_lt s hs⟩ : Fin 49) = j := Fin.ext hs'
    rw [← h6]; exact h0 s hs _

/-- A real multiple of an approximate solution is an approximate solution. -/
theorem Approx.smul {S : SysData} {ρ : ℝ} {m : ℕ} {P : ℕ → ℂ → ℂ} (h : Approx S ρ m P) (r : ℝ) :
    Approx S ρ m fun i z => (r : ℂ) * P i z := by
  have key (i : ℕ) (hi : i < 51) (k : ℕ) (h1 : (fun z => z * deriv (P i) z - ρ * z *
      (S.pathRows.getD i ⟨[], []⟩).rhs (fun j => P j z) (4 + ρ * z)) =O[𝓝[≠] 0] fun z => z ^ k) :
      (fun z => z * deriv (fun z => (r : ℂ) * P i z) z - ρ * z *
        (S.pathRows.getD i ⟨[], []⟩).rhs (fun j => (r : ℂ) * P j z) (4 + ρ * z))
          =O[𝓝[≠] 0] fun z => z ^ k := by
    refine (h1.const_mul_left (r : ℂ)).congr_left fun z => ?_
    rw [rhs_smul, deriv_const_mul_field]
    ring
  exact ⟨fun i hi => analyticAt_const.mul (h.analytic i hi), fun i hi => by simp [h.real i hi],
    fun i h1 h2 => key i (by omega) _ (h.rows i h1 h2),
    fun i h1 => key i (by omega) _ (h.ends i h1)⟩

/-- **An admitted solution near `T = 4`** is a combination of the `26` columns with real
coefficients. The coefficient `r` of the last column can be prescribed. -/
theorem exists_columns {S : SysData} (hS : IsFinal S) {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ}
    {W : ℕ → ℂ → ℂ} (hW : Continued S F g W) {m : ℕ} (hm : 3 ≤ m) {P : ℕ → Panel}
    {w n k : ℕ → ℕ} {E : ℕ → List ℕ} (hP : ∀ c < 26, Column m (P c) (w c) (n c) (k c) (E c))
    {p : ℕ} (hp : p.Prime) {A B : List (List ℤ)} (ht : StartTest P p A B) (r : ℝ) :
    ∃ a : ℕ → ℝ, a 25 = r ∧ ∀ i < 51, (fun z : ℂ => W i (4 + 7 / 4 * z) -
      ∑ c ∈ Finset.range 26, (a c : ℂ) * (P c).fnC i z) =O[𝓝[≠] 0] fun z => z ^ ordAt m i := by
  have : Fact p.Prime := ⟨hp⟩
  have hρ : ((7 / 4 : ℝ) : ℂ) = 7 / 4 := by push_cast; rfl
  have hA (c : ℕ) (hc : c < 26) := (hP c hc).approx hS hm
  -- the matrix of the values
  let H : Matrix (Fin 24) (Fin 24) ℤ := .of fun s c => headAt (P c) (freeCols.getD s 0 + 1)
  have hH : H.det ≠ 0 := by
    have h1 : H.map (Int.castRingHom (ZMod p)) *
        Matrix.of (fun c t : Fin 24 => (((B.getD c []).getD t 0 : ℤ) : ZMod p)) = 1 := by
      ext s t
      have h2 := ht.inverse s s.2 t t.2
      have h3 : (((∑ c ∈ Finset.range 24, (A.getD s []).getD c 0 * (B.getD c []).getD t 0 : ℤ)) :
          ZMod p) = ((if (s : ℕ) = t then 1 else 0 : ℤ) : ZMod p) := by
        rw [← h2]; exact (ZMod.intCast_mod _ p).symm
      rw [Finset.sum_range] at h3
      push_cast at h3
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Fin.ext_iff]
      refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) h3
      have h4 : ((headAt (P c) (freeCols.getD s 0 + 1) : ℤ) : ZMod p) =
          (((A.getD s []).getD c 0 : ℤ) : ZMod p) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).2 (by
          have := Int.dvd_of_emod_eq_zero (ht.value c c.2 s s.2)
          rwa [← dvd_neg, neg_sub] at this)
      simp only [map_apply, of_apply, H, eq_intCast, h4]
    intro h2
    have h3 := congrArg Matrix.det h1
    have h4 : (H.map (Int.castRingHom (ZMod p))).det = 0 := by
      have := (Int.castRingHom (ZMod p)).map_det H
      rw [h2, map_zero] at this
      exact this.symm
    rw [det_mul, h4, zero_mul, det_one] at h3
    exact zero_ne_one h3
  -- the values of the columns at the free entries
  let V : Matrix (Fin 24) (Fin 24) ℝ := .of fun s c => (H s c : ℝ) / 2 ^ (P c).p
  have hV : IsUnit V.det := by
    have h1 : V = H.map (Int.castRingHom ℝ) * diagonal fun c : Fin 24 => ((2 : ℝ) ^ (P c).p)⁻¹ := by
      ext s c
      rw [mul_diagonal]; simp [V, div_eq_mul_inv]
    rw [h1, det_mul, det_diagonal]
    have h2 : (H.map (Int.castRingHom ℝ)).det = (H.det : ℝ) :=
      ((Int.castRingHom ℝ).map_det H).symm
    rw [h2, isUnit_iff_ne_zero]
    exact mul_ne_zero (by exact_mod_cast hH) (Finset.prod_ne_zero_iff.2 fun c _ => by positivity)
  let U : Matrix (Fin 24) (Fin 49) ℝ := .of fun c j => ∑ s : Fin 24,
    if freeCols.getD s 0 = j then V⁻¹ c s else 0
  have hU (v : Fin 49 → ℂ) (hv : (numer 3).map (Int.cast : ℤ → ℂ) *ᵥ v = 0) :
      v = ∑ c : Fin 24, (U.map (fun x : ℝ => (x : ℂ)) *ᵥ v) c •
        fun i : Fin 49 => (P c).fnC (i + 1) 0 := by
    let y : Fin 24 → ℂ := fun s => v ⟨freeCols.getD s 0, freeCols_lt s s.2⟩
    have h1 : U.map (fun x : ℝ => (x : ℂ)) *ᵥ v = V⁻¹.map (fun x : ℝ => (x : ℂ)) *ᵥ y := by
      funext c
      simp only [mulVec, dotProduct, map_apply, U, of_apply, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single ⟨freeCols.getD s 0, freeCols_lt s s.2⟩]
      · rw [ite_eq_left rfl]
      · intro j _ hj
        rw [ite_eq_right fun h => hj (Fin.ext h.symm), Complex.ofReal_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    have h2 : V.map (fun x : ℝ => (x : ℂ)) *ᵥ (V⁻¹.map (fun x : ℝ => (x : ℂ)) *ᵥ y) = y := by
      have h3 : V.map (fun x : ℝ => (x : ℂ)) * V⁻¹.map (fun x : ℝ => (x : ℂ)) = 1 := by
        have h4 := congrArg (Complex.ofRealHom.mapMatrix) (mul_nonsing_inv V hV)
        rwa [map_mul, map_one] at h4
      rw [mulVec_mulVec, h3, one_mulVec]
    rw [h1, ← sub_eq_zero]
    refine kernel_eq_zero ?_ fun s hs hs' => ?_
    · rw [mulVec_sub, hv, mulVec_sum, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [mulVec_smul, (hA c (by omega)).kernel hS (by norm_num) (by omega), smul_zero]
    · have h3 : ∑ c, V.map (fun x : ℝ => (x : ℂ)) ⟨s, hs⟩ c *
          (V⁻¹.map (fun x : ℝ => (x : ℂ)) *ᵥ y) c = v ⟨freeCols.getD s 0, hs'⟩ :=
        congrFun h2 ⟨s, hs⟩
      rw [Pi.sub_apply, sub_eq_zero, Finset.sum_apply]
      refine h3.symm.trans (Finset.sum_congr rfl fun c _ => ?_)
      rw [Pi.smul_apply, (hP c (by omega)).fnC_zero, smul_eq_mul, mul_comm]
      congr 1
      simp [V, H]
  obtain ⟨a, a', h1, h2⟩ := exists_combination hS hW (ρ := 7 / 4) (by norm_num) hm
    (P := fun c : Fin 24 => (P c).fnC) ((hA 25 (by norm_num)).smul r) (fun c => hA c (by omega))
    (hA 24 (by norm_num)) (fun i hi hi' => by
      have h3 := ht.zero (i - 1) (by omega)
      rw [Nat.sub_add_cancel hi] at h3
      rw [(hP 24 (by norm_num)).fnC_zero, h3]; simp)
    (by
      rw [(hP 24 (by norm_num)).fnC_zero]
      exact div_ne_zero (by exact_mod_cast ht.vertex) (pow_ne_zero _ two_ne_zero)) hU
  refine ⟨fun c => if h : c < 24 then a ⟨c, h⟩ else if c = 24 then a' else r, by simp,
    fun i hi => ?_⟩
  have h3 (z : ℂ) : W i (4 + ((7 / 4 : ℝ) : ℂ) * z) - r * (P 25).fnC i z -
      ∑ c : Fin 24, (a c : ℂ) * (P c).fnC i z - a' * (P 24).fnC i z = W i (4 + 7 / 4 * z) -
      ∑ c ∈ Finset.range 26, ((if h : c < 24 then a ⟨c, h⟩ else if c = 24 then a' else r : ℝ) : ℂ) *
        (P c).fnC i z := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range, hρ]
    simp only [Fin.is_lt, dite_true, Fin.eta]
    simp
    ring
  by_cases h4 : i = 0 ∨ i = 50
  · rw [ordAt, ite_eq_left h4]
    exact (h2 i h4).congr_left h3
  · rw [ordAt, ite_eq_right h4]
    exact (h1 i (by omega) (by omega)).congr_left h3

end QED.FourLoop.SetThree.Num.Final
end
