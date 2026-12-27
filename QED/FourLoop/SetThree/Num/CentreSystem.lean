/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreData
public import QED.FourLoop.SetThree.Num.LimitMeromorphic
public import QED.Quadrature.CentreSpan
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The final system near `T = 1`, `4` and `16`

Let `T = pt l + ρ z` with `l = 1, 3, 4`, that is `pt l = 1, 4, 16`. The functions `1, ..., 49` of
the final system satisfy `z Y' = locMat l ρ z Y`, where `locMat l ρ` is analytic at `0` and
`locMat l ρ 0` is the residue. No integer different from zero is an eigenvalue of the residue.

* `centreRes_locMat`: this form of the rows `1, ..., 49` of `pathRows`.
* `isUnit_residue`: the statement about the eigenvalues.
* `exists_analytic`: the functions `1, ..., 49` of an admitted solution agree near each of the
  points `1`, `4`, `16` with functions `Y` that are analytic there, and `numer l (Y 0) = 0`.
-/

@[expose] public section

open Filter Topology Matrix Asymptotics
open QED.Quadrature QED.Quadrature.ComplexPanel
open QED.Quadrature.ComplexPanel.P2 (cev cev_cons)

namespace QED.FourLoop.SetThree.Num.Final

/-- The index of one of the points `1`, `4`, `16`. -/
def IsPoint (l : ℕ) : Prop := l = 1 ∨ l = 3 ∨ l = 4

theorem IsPoint.lt {l : ℕ} (h : IsPoint l) : l < 5 := by rcases h with rfl | rfl | rfl <;> norm_num

theorem IsPoint.pos {l : ℕ} (h : IsPoint l) : 0 < pt l := by
  rcases h with rfl | rfl | rfl <;> decide

theorem IsPoint.expo_le {l : ℕ} (h : IsPoint l) {i : ℕ} (hi : i < 49) : expo (i + 1) l ≤ 1 := by
  obtain ⟨h1, h2, h3, -⟩ := simple i hi
  rcases h with rfl | rfl | rfl <;> assumption

theorem pt_ne {l k : ℕ} (hl : l < 5) (hk : k < 5) (h : k ≠ l) : pt l - pt k ≠ 0 := by
  interval_cases l <;> interval_cases k <;> first | exact absurd rfl h | decide

theorem cev_int (l : List ℤ) (c : ℤ) : cev l (c : ℂ) = evZ l c := by
  induction l with
  | nil => simp [cev, evZ]
  | cons a l ih =>
    rw [cev_cons, ih]
    change _ = ((a + c * evZ l c : ℤ) : ℂ)
    push_cast; rfl

theorem analyticAt_cev (l : List ℤ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun z => cev l (f z)) z := by
  induction l with
  | nil => exact analyticAt_const
  | cons a l ih => exact analyticAt_const.add (hf.mul ih)

theorem pev_fac (e : List ℕ) (T : ℂ) :
    pev (facRow fac e) T = ∏ k ∈ Finset.range 5, (T - pt k) ^ e.getD k 0 := by
  rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, e⟩⟩⟩⟩⟩ <;>
    simp [facRow, fac, pev, cev, pt, Finset.prod_range_succ, sub_eq_neg_add, mul_assoc]

/-- The denominator of the row `i` without the factor `T - pt l`. -/
noncomputable def cden (l i : ℕ) (T : ℂ) : ℂ :=
  ak.getD i 0 * ∏ k ∈ Finset.range 5, if k = l then 1 else (T - pt k) ^ expo i k

theorem cden_mul {l : ℕ} (hl : l < 5) (i : ℕ) (T : ℂ) :
    (ak.getD i 0 : ℂ) * pev (facRow fac (ae.getD i [])) T = (T - pt l) ^ expo i l * cden l i T := by
  have h1 : ∏ k ∈ Finset.range 5, (T - pt k) ^ expo i k = (T - pt l) ^ expo i l *
      ∏ k ∈ Finset.range 5, if k = l then 1 else (T - pt k) ^ expo i k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hl),
      ← Finset.mul_prod_erase (Finset.range 5) (fun k => if k = l then 1 else _)
        (Finset.mem_range.2 hl), ite_eq_left rfl, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun k hk => (ite_eq_right (Finset.ne_of_mem_erase hk)).symm
  rw [pev_fac, cden, mul_left_comm, ← h1]
  rfl

theorem cden_int (l i : ℕ) : cden l i (pt l) = denom l i := by
  rw [cden, denom]
  push_cast
  rfl

theorem denom_ne {l i : ℕ} (hl : l < 5) (hi : i < 50) : denom l i ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast ak_ne i hi) (Finset.prod_ne_zero_iff.2 fun k hk => ?_)
  split_ifs with h
  · exact one_ne_zero
  · exact pow_ne_zero _ (pt_ne hl (Finset.mem_range.1 hk) h)

theorem analyticAt_cden (l i : ℕ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun z => cden l i (f z)) z := by
  refine analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun k _ => ?_)
  split_ifs
  · exact analyticAt_const
  · exact (hf.sub analyticAt_const).pow _

/-- **The matrix of the functions `1, ..., 49`** near the point `pt l`, multiplied by the distance:
`T = pt l + ρ z`. -/
noncomputable def locMat (l : ℕ) (ρ z : ℂ) : Matrix (Fin 49) (Fin 49) ℂ :=
  .of fun i j => (if expo (i + 1) l = 0 then ρ * z else 1) *
    cev (entry (i + 1) (j + 1)) (pt l + ρ * z) / cden l (i + 1) (pt l + ρ * z)

theorem locMat_zero (l : ℕ) (ρ : ℂ) (i j : Fin 49) :
    locMat l ρ 0 i j = numer l i j / denom l (i + 1) := by
  rw [locMat, of_apply, mul_zero, add_zero, cden_int, cev_int, numer, of_apply]
  split_ifs <;> simp

theorem analyticAt_line (l : ℕ) (ρ : ℂ) : AnalyticAt ℂ (fun z : ℂ => (pt l : ℂ) + ρ * z) 0 := by
  fun_prop

theorem analyticAt_locMat {l : ℕ} (hl : l < 5) (ρ : ℂ) (i j : Fin 49) :
    AnalyticAt ℂ (fun z => locMat l ρ z i j) 0 := by
  have h0 := analyticAt_line l ρ
  refine AnalyticAt.div (AnalyticAt.mul ?_ (analyticAt_cev _ h0)) (analyticAt_cden _ _ h0) ?_
  · split_ifs
    · fun_prop
    · exact analyticAt_const
  · rw [mul_zero, add_zero, cden_int]
    exact_mod_cast denom_ne hl (by omega)

/-- The error of the functions `V` in the row `i` of the system, multiplied by `z`. -/
noncomputable def rowRes (S : SysData) (l : ℕ) (ρ : ℂ) (V : ℕ → ℂ → ℂ) (i : ℕ) (z : ℂ) : ℂ :=
  z * deriv (V i) z -
    ρ * z * (S.pathRows.getD i ⟨[], []⟩).rhs (fun j => V j z) (pt l + ρ * z)

variable {S : SysData}

/-- The right side of the row `i` of the matrix `A`. -/
theorem rhs_row (h : IsFinal S) {i : ℕ} (hi : i < 50) (Z : ℕ → ℂ) (T : ℂ) :
    (S.pathRows.getD i ⟨[], []⟩).rhs Z T = ∑ j ∈ Finset.range 50,
      cev (entry i j) T / (ak.getD i 0 * pev (facRow fac (ae.getD i [])) T) * Z j := by
  rw [S.pathRows_lt (by rw [h.n]; exact hi), SysData.rhs_rowA, SysData.pev_rowA, h.F, h.ak, h.ae,
    Finset.sum_range (fun j => cev (entry i j) T / _ * Z j)]
  have key : ∀ n, n = 50 → ∑ j : Fin n, cev ((S.am.getD i []).getD j []) T /
      (ak.getD i 0 * pev (facRow fac (ae.getD i [])) T) * Z j = ∑ j : Fin 50, cev (entry i j) T /
      (ak.getD i 0 * pev (facRow fac (ae.getD i [])) T) * Z j := by
    rintro n rfl
    exact Finset.sum_congr rfl fun j _ => by rw [h.am i hi j j.2]; rfl
  exact key _ h.n

/-- **The rows `1, ..., 49` near a singular point.** -/
theorem centreRes_locMat (h : IsFinal S) {l : ℕ} (hl : IsPoint l) {ρ : ℂ} (hρ : ρ ≠ 0)
    {V : ℕ → ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hV : ∀ i < 49, DifferentiableAt ℂ (V (i + 1)) z)
    (i : Fin 49) :
    centreRes (locMat l ρ) (fun z (i : Fin 49) => V (i + 1) z) z i = rowRes S l ρ V (i + 1) z := by
  have h1 : deriv (fun z (i : Fin 49) => V (i + 1) z) z = fun i : Fin 49 => deriv (V (i + 1)) z :=
    (hasDerivAt_pi.2 fun i : Fin 49 => (hV i i.2).hasDerivAt).deriv
  rw [centreRes, h1, rowRes, rhs_row h (by omega)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  rw [Finset.sum_range_succ', (simple i i.2).2.2.2, Finset.sum_range]
  congr 1
  rw [mul_add, Finset.mul_sum, show cev [] ((pt l : ℂ) + ρ * z) = 0 from rfl, zero_div, zero_mul,
    mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cden_mul hl.lt, locMat, of_apply, add_sub_cancel_left, ← mul_assoc]
  congr 1
  have h2 : ρ * z ≠ 0 := mul_ne_zero hρ hz
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hl.expo_le i.2) with h3 | h3
  · rw [h3, ite_eq_left rfl, pow_zero, one_mul, mul_div_assoc]
  · rw [h3, ite_eq_right one_ne_zero, pow_one, one_mul, ← mul_div_assoc, mul_div_mul_left _ _ h2]

/-! ### The eigenvalues of the residue -/

theorem isUnit_of_test {l : ℕ} (hl : l < 5) (ρ : ℂ) {L s t : ℤ} {M : List (List ℤ)} {a b : ℕ}
    (ht : t = L * s) (hL : L ≠ 0) (hs : Odd s) (hM : M.length ≤ 49) (hr : ∀ i < 49, ResRow l L M i)
    (hk : ∀ k < 49, ListMatrix.killRow M t a b k = true) {j : ℤ} (hj : j ≠ 0) :
    IsUnit ((j : ℂ) • (1 : Matrix (Fin 49) (Fin 49) ℂ) - locMat l ρ 0).det := by
  subst ht
  refine isUnit_of_factors (a := a) (b := b) hs ?_ hj
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  let f := (Int.castRingHom ℂ).mapMatrix (m := Fin 49)
  have h1 : f (ListMatrix.mat 49 M) = (L : ℂ) • locMat l ρ 0 := by
    ext i j
    have h2 : (denom l (i + 1) : ℂ) ≠ 0 := by exact_mod_cast denom_ne hl (by omega)
    have h3 : (((M.getD i []).getD j 0 * denom l (i + 1) : ℤ) : ℂ) = ((L * numer l i j : ℤ) : ℂ) :=
      congrArg _ (hr i i.2 j j.2)
    push_cast at h3
    rw [Matrix.smul_apply, locMat_zero, smul_eq_mul, ← mul_div_assoc, eq_div_iff h2, ← h3]
    rfl
  have h4 := congrArg f (ListMatrix.eq_zero_of_killRow hM hk)
  rw [map_mul, map_pow, map_pow, map_add, map_mul, map_intCast, map_ofNat, h1, map_zero] at h4
  have h5 : 2 * (L : ℂ) • locMat l ρ 0 + ((L * s : ℤ) : Matrix (Fin 49) (Fin 49) ℂ) =
      (L : ℂ) • (2 * locMat l ρ 0 + (s : Matrix (Fin 49) (Fin 49) ℂ)) := by
    rw [smul_add, mul_smul_comm]
    congr 1
    ext i k
    simp [Matrix.intCast_apply]
  rw [h5, smul_pow, smul_pow, smul_mul_smul_comm, ← pow_add] at h4
  exact (smul_eq_zero.1 h4).resolve_left (pow_ne_zero _ hL')

/-- **No integer `j ≠ 0` is an eigenvalue of the residue** at `T = 1`, `4` or `16`. -/
theorem isUnit_residue {l : ℕ} (hl : IsPoint l) (ρ : ℂ) {j : ℤ} (hj : j ≠ 0) :
    IsUnit ((j : ℂ) • (1 : Matrix (Fin 49) (Fin 49) ℂ) - locMat l ρ 0).det := by
  rcases hl with rfl | rfl | rfl
  · exact isUnit_of_test (L := 3) (s := 1) (a := 2) (b := 0) (by norm_num) ρ (by norm_num)
      (by norm_num) (by decide) (by decide) resOne_row resOne_kill hj
  · exact isUnit_of_test (L := 25564363440) (s := 1) (a := 3) (b := 3) (by norm_num) ρ (by norm_num)
      (by norm_num) (by decide) (by decide) resFour_row resFour_kill hj
  · exact isUnit_of_test (L := 2) (s := -3) (a := 1) (b := 1) (by norm_num) ρ (by norm_num)
      (by norm_num) (by decide) (by decide) resSixteen_row resSixteen_kill hj

/-- The kernel of the residue is the kernel of the matrix of its numerators. -/
theorem numer_mulVec {l : ℕ} (hl : l < 5) (ρ : ℂ) {v : Fin 49 → ℂ} (h : locMat l ρ 0 *ᵥ v = 0) :
    (numer l).map (Int.cast : ℤ → ℂ) *ᵥ v = 0 := by
  funext i
  have h1 := congrFun h i
  have h2 : (denom l (i + 1) : ℂ) ≠ 0 := by exact_mod_cast denom_ne hl (by omega)
  simp only [mulVec, dotProduct, locMat_zero, Pi.zero_apply, map_apply] at h1 ⊢
  rw [← mul_zero (denom l (i + 1) : ℂ), ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ h2]

/-! ### The admitted solutions -/

section Solution

variable {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ} {W : ℕ → ℂ → ℂ}

/-- The denominators are not zero near a singular point. -/
theorem eventually_den_ne (h : IsFinal S) {l : ℕ} (hl : IsPoint l) {ρ : ℂ} (hρ : ρ ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < ((pt l : ℂ) + ρ * z).re ∧ ∀ i < S.n + 1,
      pev (S.pathRows.getD i ⟨[], []⟩).den (pt l + ρ * z) ≠ 0 := by
  have h0 : Tendsto (fun z : ℂ => (pt l : ℂ) + ρ * z) (𝓝 0) (𝓝 (pt l)) := by
    simpa using (analyticAt_line l ρ).continuousAt.tendsto
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < ((pt l : ℂ) + ρ * z).re :=
    ((Complex.continuous_re.tendsto _).comp h0).eventually_const_lt
      (by simpa using (Int.cast_pos (R := ℝ)).2 hl.pos)
  have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ k ∈ Finset.range 5, (pt l : ℂ) + ρ * z - pt k ≠ 0 := by
    refine (Finset.eventually_all _).2 fun k hk => ?_
    rcases eq_or_ne k l with rfl | hkl
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [add_sub_cancel_left]
      exact mul_ne_zero hρ hz
    · refine ((h0.sub_const (pt k : ℂ)).eventually_ne ?_).filter_mono nhdsWithin_le_nhds
      exact_mod_cast pt_ne hl.lt (Finset.mem_range.1 hk) hkl
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2] with z hz hz2
  refine ⟨hz, fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · rw [S.pathRows_lt hi, SysData.pev_rowA, h.F, h.ak, h.ae, pev_fac]
    exact mul_ne_zero (by exact_mod_cast ak_ne i (h.n ▸ hi))
      (Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (hz2 k hk))
  · have h3 := hz2 0 (by decide)
    have h4 := hz2 3 (by decide)
    rw [S.pathRows_last]
    simp only [pev, SysData.rowK, cev, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.foldr_cons, List.foldr_nil]
    rw [show pt 0 = 0 from rfl, Int.cast_zero, sub_zero] at h3
    rw [show pt 3 = 4 from rfl] at h4
    refine mul_ne_zero (by norm_num) (mul_ne_zero ?_ (mul_ne_zero ?_ (mul_ne_zero ?_ one_ne_zero)))
    · simpa using h3
    · simpa using h3
    · intro h5; apply h4; rw [← h5]; push_cast; ring

/-- The solution in the variable `z` satisfies the rows of the system. -/
theorem eventually_rowRes (h : IsFinal S) (hW : Continued S F g W) {l : ℕ} (hl : IsPoint l) {ρ : ℂ}
    (hρ : ρ ≠ 0) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i < 51,
      DifferentiableAt ℂ (fun z => W i (pt l + ρ * z)) z ∧
      rowRes S l ρ (fun i z => W i (pt l + ρ * z)) i z = 0 := by
  filter_upwards [eventually_den_ne h hl hρ] with z hz i hi
  have h1 := hW.deriv _ hz.1 hz.2 i (by rw [h.n]; exact hi)
  have h2 : HasDerivAt (fun z : ℂ => (pt l : ℂ) + ρ * z) ρ z := by
    simpa using ((hasDerivAt_id z).const_mul ρ).const_add (pt l : ℂ)
  have h3 := h1.comp z h2
  refine ⟨h3.differentiableAt, ?_⟩
  rw [rowRes, show (fun z => W i (pt l + ρ * z)) = W i ∘ fun z : ℂ => (pt l : ℂ) + ρ * z from rfl,
    h3.deriv]
  ring

theorem meromorphicAt_line (h : IsFinal S) (hW : Continued S F g W) {l : ℕ} (hl : IsPoint l) (ρ : ℂ)
    {i : ℕ} (hi : i < 51) : MeromorphicAt (fun z => W i (pt l + ρ * z)) 0 := by
  have h1 : MeromorphicAt (W i) ((fun z : ℂ => (pt l : ℂ) + ρ * z) 0) := by
    simpa using hW.meromorphic i (by rw [h.n]; omega) (pt l)
      (by simpa using (Int.cast_pos (R := ℝ)).2 hl.pos)
  exact h1.comp_analyticAt (g := fun z : ℂ => (pt l : ℂ) + ρ * z) (by fun_prop)

theorem eventually_centreRes (h : IsFinal S) (hW : Continued S F g W) {l : ℕ} (hl : IsPoint l)
    {ρ : ℂ} (hρ : ρ ≠ 0) : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      centreRes (locMat l ρ) (fun z (i : Fin 49) => W (i + 1) (pt l + ρ * z)) z = 0 := by
  filter_upwards [eventually_rowRes h hW hl hρ, self_mem_nhdsWithin] with z hz h0
  funext i
  rw [centreRes_locMat (V := fun i z => W i (pt l + ρ * z)) h hl hρ h0
    (fun i hi => (hz (i + 1) (by omega)).1) i]
  exact (hz (i + 1) (by omega)).2

/-- **An admitted solution at `T = 1`, `4` and `16`**: after a change of the values at the point,
the functions `1, ..., 49` are analytic, and their values are in the kernel of the residue. The
solutions with the exponents `-1/2` at `4` and `3/2` at `16` do not occur, because the functions
are meromorphic. -/
theorem exists_analytic (h : IsFinal S) (hW : Continued S F g W) {l : ℕ} (hl : IsPoint l) {ρ : ℂ}
    (hρ : ρ ≠ 0) : ∃ Y : ℂ → Fin 49 → ℂ, AnalyticAt ℂ Y 0 ∧
      (∀ᶠ z in 𝓝[≠] 0, ∀ i : Fin 49, Y z i = W (i + 1) (pt l + ρ * z)) ∧
      (numer l).map (Int.cast : ℤ → ℂ) *ᵥ Y 0 = 0 := by
  obtain ⟨Y, h1, h2, h3⟩ := centre_analytic (analyticAt_locMat hl.lt ρ)
    (fun i => meromorphicAt_line h hW hl ρ (i := i + 1) (by omega))
    (eventually_centreRes h hW hl hρ)
    fun j hj => isUnit_residue hl ρ hj
  exact ⟨Y, h1, h2.mono fun z hz i => congrFun hz i, numer_mulVec hl.lt ρ h3⟩

end Solution

end QED.FourLoop.SetThree.Num.Final
end
