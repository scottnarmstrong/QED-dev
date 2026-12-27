/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The admitted solutions near `T = 4` as combinations of approximate solutions

Let `T = 4 + ρ z` with a real number `ρ ≠ 0`. `Approx S ρ m P` says that the functions `P 0, ...,
P 50` are analytic at `z = 0`, are real there, and solve the system `pathRows` up to the order `m`
in the rows `1, ..., 49` and up to the order `m - 2` in the rows `0` (the vertex) and `50` (the
integral).

`exists_combination`: let `P₀`, `P c` and `E` be such functions. The values `P c 0` of the
functions `1, ..., 49` span the kernel of the residue, with coefficients from a real matrix `U`.
At `z = 0` the functions `1, ..., 49` of `E` are zero, but not its function `0`. Then an admitted
solution is `P₀ + ∑ c, a c * P c + a' * E` with real numbers `a c` and `a'`, up to the order `m`
for the functions `1, ..., 49` and up to the order `m - 2` for the vertex and the integral.

The free constant of the vertex is the coefficient `a'`. The integral has no free constant, because
the residue of its row is `-1/2` and the integral is analytic at `T = 4`.
-/

@[expose] public section

open Filter Topology Matrix Asymptotics
open QED.Quadrature QED.Quadrature.ComplexPanel
open QED.Quadrature.ComplexPanel.P2 (cev cev_cons)

namespace QED.FourLoop.SetThree.Num.Final

/-- **Approximate solutions of the system near `T = 4`**, where `T = 4 + ρ z`. -/
structure Approx (S : SysData) (ρ : ℝ) (m : ℕ) (P : ℕ → ℂ → ℂ) : Prop where
  analytic : ∀ i < 51, AnalyticAt ℂ (P i) 0
  real : ∀ i < 51, (P i 0).im = 0
  rows : ∀ i, 1 ≤ i → i < 50 → (fun z => z * deriv (P i) z - ρ * z *
    (S.pathRows.getD i ⟨[], []⟩).rhs (fun j => P j z) (4 + ρ * z)) =O[𝓝[≠] 0] fun z => z ^ m
  ends : ∀ i, i = 0 ∨ i = 50 → (fun z => z * deriv (P i) z - ρ * z *
    (S.pathRows.getD i ⟨[], []⟩).rhs (fun j => P j z) (4 + ρ * z)) =O[𝓝[≠] 0] fun z => z ^ (m - 2)

/-! ### Linear combinations -/

theorem rhs_sub (r : RowD) (Y Z : ℕ → ℂ) (T : ℂ) :
    r.rhs (fun j => Y j - Z j) T = r.rhs Y T - r.rhs Z T := by
  rw [RowD.rhs, RowD.rhs, RowD.rhs]
  induction r.ent with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem rhs_smul (r : RowD) (a : ℂ) (Z : ℕ → ℂ) (T : ℂ) :
    r.rhs (fun j => a * Z j) T = a * r.rhs Z T := by
  rw [RowD.rhs, RowD.rhs]
  induction r.ent with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

variable {S : SysData} {l : ℕ} {ρ z : ℂ} {i : ℕ} {U V : ℕ → ℂ → ℂ}

theorem rowRes_sub (hU : DifferentiableAt ℂ (U i) z) (hV : DifferentiableAt ℂ (V i) z) :
    rowRes S l ρ (fun i z => U i z - V i z) i z = rowRes S l ρ U i z - rowRes S l ρ V i z := by
  rw [rowRes, rowRes, rowRes, rhs_sub, deriv_fun_sub hU hV]; ring

theorem rowRes_smul (a : ℂ) (hV : DifferentiableAt ℂ (V i) z) :
    rowRes S l ρ (fun i z => a * V i z) i z = a * rowRes S l ρ V i z := by
  rw [rowRes, rowRes, rhs_smul, deriv_const_mul a hV]; ring

theorem rowRes_sum {q : ℕ} (a : Fin q → ℂ) {P : Fin q → ℕ → ℂ → ℂ}
    (hP : ∀ c, DifferentiableAt ℂ (P c i) z) (s : Finset (Fin q)) :
    rowRes S l ρ (fun i z => ∑ c ∈ s, a c * P c i z) i z =
      ∑ c ∈ s, a c * rowRes S l ρ (P c) i z := by
  induction s using Finset.induction_on with
  | empty =>
    have h := rhs_smul (S.pathRows.getD i ⟨[], []⟩) 0 (fun _ => 0) (pt l + ρ * z)
    simp only [zero_mul] at h
    simp only [rowRes, Finset.sum_empty, h]
    simp
  | insert c s hc ih =>
    have h1 : DifferentiableAt ℂ (fun z => ∑ c ∈ s, a c * P c i z) z :=
      DifferentiableAt.fun_sum fun c _ => (hP c).const_mul (a c)
    have h2 : rowRes S l ρ (fun i z => ∑ c ∈ insert c s, a c * P c i z) i z =
        rowRes S l ρ (fun i z => a c * P c i z - (-1) * ∑ c ∈ s, a c * P c i z) i z := by
      congr 1
      funext i z
      rw [Finset.sum_insert hc]; ring
    rw [h2, rowRes_sub (U := fun i z => a c * P c i z)
      (V := fun i z => (-1) * ∑ c ∈ s, a c * P c i z) ((hP c).const_mul _) (h1.const_mul _),
      rowRes_smul _ (hP c), rowRes_smul (V := fun i z => ∑ c ∈ s, a c * P c i z) _ h1, ih,
      Finset.sum_insert hc]
    ring

/-! ### The vertex and the integral -/

/-- The product of the row `0` with functions of the order `m` has the order `m - 2`. -/
theorem first_isBigO (h : IsFinal S) (hρ : ρ ≠ 0) {m : ℕ} (hm : 2 ≤ m) {V : ℕ → ℂ → ℂ}
    (hV : ∀ i, 1 ≤ i → i < 50 → V i =O[𝓝[≠] 0] fun z => z ^ m) :
    (fun z => ρ * z * (S.pathRows.getD 0 ⟨[], []⟩).rhs (fun j => V j z) (pt 3 + ρ * z))
      =O[𝓝[≠] 0] fun z => z ^ (m - 2) := by
  let φ : ℕ → ℂ → ℂ := fun j z => cev (entry 0 j) (pt 3 + ρ * z) / (ρ ^ 2 * cden 3 0 (pt 3 + ρ * z))
  have hφ (j) : φ j =O[𝓝[≠] 0] fun _ => (1 : ℂ) := by
    have h0 := analyticAt_line 3 ρ
    have h1 : AnalyticAt ℂ (φ j) 0 := by
      refine (analyticAt_cev _ h0).div (analyticAt_const.mul (analyticAt_cden _ _ h0)) ?_
      rw [mul_zero, add_zero, cden_int]
      exact mul_ne_zero (pow_ne_zero _ hρ)
        (by exact_mod_cast denom_ne (l := 3) (i := 0) (by norm_num) (by norm_num))
    exact (h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  have h1 : (fun z => ∑ j ∈ Finset.range 49, (z ^ 2)⁻¹ * (φ (j + 1) z * V (j + 1) z))
      =O[𝓝[≠] 0] fun z => (z ^ 2)⁻¹ * (1 * z ^ m) :=
    IsBigO.fun_sum fun j hj => (isBigO_refl _ _).mul
      ((hφ _).mul (hV (j + 1) (by omega) (by have := Finset.mem_range.1 hj; omega)))
  refine h1.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : z ≠ 0 := hz
    rw [rhs_row h (by norm_num), Finset.sum_range_succ' _ 49, first_row.1,
      show cev [] ((pt 3 : ℂ) + ρ * z) = 0 from rfl, zero_div, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cden_mul (l := 3) (by norm_num), first_row.2, add_sub_cancel_left]
    simp only [φ]
    rcases eq_or_ne (cden 3 0 ((pt 3 : ℂ) + ρ * z)) 0 with h2 | h2
    · simp [h2]
    · field_simp
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz : z ^ 2 ≠ 0 := pow_ne_zero _ hz
    rw [one_mul, inv_mul_eq_iff_eq_mul₀ hz, ← pow_add]
    congr 1; omega

/-- The vertex, if the functions `1, ..., 49` have the order `m`. -/
theorem order_first (h : IsFinal S) (hρ : ρ ≠ 0) {m : ℕ} (hm : 3 ≤ m) {V : ℕ → ℂ → ℂ}
    (h0 : MeromorphicAt (V 0) 0) (hV : ∀ i, 1 ≤ i → i < 50 → V i =O[𝓝[≠] 0] fun z => z ^ m)
    (hr : rowRes S 3 ρ V 0 =O[𝓝[≠] 0] fun z => z ^ (m - 2)) :
    ∃ y, Tendsto (V 0) (𝓝[≠] 0) (𝓝 y) ∧ (y = 0 → V 0 =O[𝓝[≠] 0] fun z => z ^ (m - 2)) := by
  obtain ⟨y, -, h1, h2⟩ := centre_scalar (m := m - 2) (by omega) (h := fun _ => 0)
    analyticAt_const h0
    ((hr.add (first_isBigO h hρ (by omega) hV)).congr_left fun z => by rw [rowRes]; ring)
    fun j hj _ => by exact_mod_cast hj
  exact ⟨y, h1, h2⟩

/-- The integral, if the vertex has the order `m`. -/
theorem order_last (h : IsFinal S) (hρ : ρ ≠ 0) {m : ℕ} (hm : 1 ≤ m) {V : ℕ → ℂ → ℂ}
    (h0 : MeromorphicAt (V 50) 0) (hV : V 0 =O[𝓝[≠] 0] fun z => z ^ m)
    (hr : rowRes S 3 ρ V 50 =O[𝓝[≠] 0] fun z => z ^ m) : V 50 =O[𝓝[≠] 0] fun z => z ^ m := by
  have hp : ((pt 3 : ℤ) : ℂ) = 4 := by rw [show pt 3 = 4 from rfl]; norm_num
  have h4 : AnalyticAt ℂ (fun z : ℂ => 4 + ρ * z) 0 := by fun_prop
  have hψ : AnalyticAt ℂ (fun z : ℂ => ρ * z * ((4 + ρ * z + 2) / (3 * (4 + ρ * z) ^ 2))) 0 := by
    refine AnalyticAt.mul (by fun_prop) (AnalyticAt.div (by fun_prop) (by fun_prop) ?_)
    simp
  have h1 := (hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ |>.mul hV
  have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 4 + ρ * z ≠ 0 :=
    (h4.continuousAt.eventually_ne (by simp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, h3, -, h5⟩ := centre_scalar hm (h := fun z => -2 / (4 + ρ * z))
    (analyticAt_const.div h4 (by simp)) h0 ((hr.add (h1.congr_right fun z => one_mul _)).congr' (by
      filter_upwards [h2, self_mem_nhdsWithin] with z h2 hz
      have hz : z ≠ 0 := hz
      have h6 : (S.pathRows.getD 50 ⟨[], []⟩).rhs (fun j => V j z) (4 + ρ * z) =
          (4 + ρ * z + 2) / (3 * (4 + ρ * z) ^ 2) * V 0 z -
            2 / ((4 + ρ * z) * (ρ * z)) * V 50 z := by
        have h7 := S.pathRows_last
        rw [h.n] at h7
        have e1 : pev S.rowK.den (4 + ρ * z) = 3 * ((4 + ρ * z) ^ 2 * (ρ * z)) := by
          simp only [pev, SysData.rowK, cev, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, List.foldr_cons, List.foldr_nil]
          push_cast; ring
        rw [h7, RowD.rhs, e1]
        simp only [SysData.rowK, h.i₀, h.n, cev, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.foldr_cons, List.foldr_nil]
        push_cast
        field_simp
        ring
      rw [rowRes, hp, h6]
      have hu : ρ * z ≠ 0 := mul_ne_zero hρ hz
      generalize 4 + ρ * z = T at h2 ⊢
      generalize ρ * z = u at hu ⊢
      rw [← div_div]
      field_simp
      ring) EventuallyEq.rfl) fun j _ _ h6 => by
        have h7 : (j : ℂ) * 2 = -1 := by rw [h6]; norm_num
        have h8 : j * 2 = -1 := by exact_mod_cast h7
        omega
  refine h5 ((mul_eq_zero.1 h3).resolve_left ?_)
  norm_num

/-! ### The combination -/

section Solution

variable {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ} {W : ℕ → ℂ → ℂ} {ρ : ℝ} {m : ℕ}

theorem Approx.rowRes_rows {P : ℕ → ℂ → ℂ} (hP : Approx S ρ m P) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i < 50) :
    rowRes S 3 ρ P i =O[𝓝[≠] 0] fun z => z ^ m := by
  have h := hP.rows i h1 h2
  refine h.congr_left fun z => ?_
  rw [rowRes, show pt 3 = 4 from rfl, Int.cast_ofNat]

theorem Approx.rowRes_ends {P : ℕ → ℂ → ℂ} (hP : Approx S ρ m P) {i : ℕ} (h1 : i = 0 ∨ i = 50) :
    rowRes S 3 ρ P i =O[𝓝[≠] 0] fun z => z ^ (m - 2) := by
  have h := hP.ends i h1
  refine h.congr_left fun z => ?_
  rw [rowRes, show pt 3 = 4 from rfl, Int.cast_ofNat]

theorem Approx.eventually {P : ℕ → ℂ → ℂ} (hP : Approx S ρ m P) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i < 51, DifferentiableAt ℂ (P i) z := by
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i ∈ Finset.range 51, DifferentiableAt ℂ (P i) z :=
    (Finset.eventually_all _).2 fun i hi => (hP.analytic i (Finset.mem_range.1 hi)
      ).eventually_analyticAt.mono fun z hz => hz.differentiableAt
  exact (h1.mono fun z hz i hi => hz i (Finset.mem_range.2 hi)).filter_mono nhdsWithin_le_nhds

/-- The functions `1, ..., 49` of an approximate solution as an approximate solution of their own
system. -/
theorem Approx.centreRes (h : IsFinal S) (hρ : ρ ≠ 0) {P : ℕ → ℂ → ℂ} (hP : Approx S ρ m P) :
    centreRes (locMat 3 ρ) (fun z (i : Fin 49) => P (i + 1) z) =O[𝓝[≠] 0] fun z => z ^ m := by
  refine isBigO_pi.2 fun i => (hP.rowRes_rows (i := i + 1) (by omega) (by omega)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hP.eventually, self_mem_nhdsWithin] with z hz h0
  exact (centreRes_locMat h (.inr (.inl rfl)) (by exact_mod_cast hρ) h0
    (fun i hi => hz (i + 1) (by omega)) i).symm

theorem Approx.analyticAt {P : ℕ → ℂ → ℂ} (hP : Approx S ρ m P) :
    AnalyticAt ℂ (fun z (i : Fin 49) => P (i + 1) z) 0 :=
  analyticAt_pi_iff.2 fun i => hP.analytic (i + 1) (by omega)

/-- An approximate solution whose functions `1, ..., 49` are zero at `z = 0`. -/
theorem Approx.order (h : IsFinal S) (hρ : ρ ≠ 0) (hm : 1 ≤ m) {P : ℕ → ℂ → ℂ} (hP : Approx S ρ m P)
    (h0 : ∀ i, 1 ≤ i → i < 50 → P i 0 = 0) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 50) :
    P i =O[𝓝[≠] 0] fun z => z ^ m := by
  obtain ⟨y, -, h3, h4⟩ := centre_order hm (analyticAt_locMat (l := 3) (by norm_num) ρ)
    (fun i => (hP.analytic (i + 1) (by omega)).meromorphicAt) (hP.centreRes h hρ)
    fun j hj _ => isUnit_residue (.inr (.inl rfl)) ρ hj
  have h5 : y = 0 := by
    refine tendsto_nhds_unique h3 ((hP.analyticAt.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq ?_)
    congr 1
    funext i
    exact h0 (i + 1) (by omega) (by omega)
  have h6 := isBigO_pi.1 (h4 h5) ⟨i - 1, by omega⟩
  simpa only [Nat.sub_add_cancel h1] using h6

/-- The limits of the functions `1, ..., 49` at `T = 4` are real, because the functions are real at
the real points on both sides. -/
theorem limit_real (h : IsFinal S) (hW : Continued S F g W) (hρ : ρ ≠ 0) {i : ℕ} (hi : i < 50)
    {y : ℂ}
    (hy : Tendsto (fun z : ℂ => W i (pt 3 + ρ * z)) (𝓝[≠] 0) (𝓝 y)) : y.im = 0 := by
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.2 ht
  have h2 := (Complex.continuous_im.tendsto y).comp (hy.comp h1)
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  have h3 : Tendsto (fun t : ℝ => 4 + ρ * t) (𝓝 0) (𝓝 4) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h4 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 1 < 4 + ρ * t ∧ 4 + ρ * t < 16 :=
    ((h3.eventually_const_lt (by norm_num)).and (h3.eventually_lt_const (by norm_num))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [h4, self_mem_nhdsWithin] with t ht h0
  have h5 : 4 + ρ * t ∉ S.sing := by
    rw [h.sing]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ht.1.ne', by simpa using ⟨hρ, h0⟩, ht.2.ne⟩
  have h6 := hW.eq (4 + ρ * t) (by linarith [ht.1]) h5 ⟨i, h.n ▸ hi⟩
  have h7 : ((pt 3 : ℤ) : ℂ) + ρ * (t : ℂ) = ((4 + ρ * t : ℝ) : ℂ) := by
    rw [show pt 3 = 4 from rfl]; push_cast; rfl
  simp only [Function.comp_apply, h7]
  rw [h6, Complex.ofReal_im]

/-- The values of an approximate solution at `T = 4` are in the kernel of the residue. -/
theorem Approx.kernel (h : IsFinal S) (hρ : ρ ≠ 0) (hm : 1 ≤ m) {P : ℕ → ℂ → ℂ}
    (hP : Approx S ρ m P) :
    (numer 3).map (Int.cast : ℤ → ℂ) *ᵥ (fun i : Fin 49 => P (i + 1) 0) = 0 := by
  obtain ⟨y, h1, h2, -⟩ := centre_order hm (analyticAt_locMat (l := 3) (by norm_num) ρ)
    (fun i => (hP.analytic (i + 1) (by omega)).meromorphicAt) (hP.centreRes h hρ)
    fun j hj _ => isUnit_residue (.inr (.inl rfl)) ρ hj
  rw [tendsto_nhds_unique h2 (hP.analyticAt.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds)] at h1
  exact numer_mulVec (l := 3) (by norm_num) ρ h1

/-- **An admitted solution near `T = 4`**: with `T = 4 + ρ z` it is a combination of approximate
solutions with real coefficients. The residual terms have the order `m` for the functions
`1, ..., 49` and `m - 2` for the vertex and the integral. -/
theorem exists_combination (h : IsFinal S) (hW : Continued S F g W) (hρ : ρ ≠ 0) (hm : 3 ≤ m)
    {q : ℕ}
    {P₀ E : ℕ → ℂ → ℂ} {P : Fin q → ℕ → ℂ → ℂ} (h₀ : Approx S ρ m P₀) (hP : ∀ c, Approx S ρ m (P c))
    (hE : Approx S ρ m E) (hE0 : ∀ i, 1 ≤ i → i < 50 → E i 0 = 0) (hE1 : E 0 0 ≠ 0)
    {U : Matrix (Fin q) (Fin 49) ℝ}
    (hU : ∀ v, (numer 3).map (Int.cast : ℤ → ℂ) *ᵥ v = 0 →
      v = ∑ c, (U.map (fun x : ℝ => (x : ℂ)) *ᵥ v) c • fun i : Fin 49 => P c (i + 1) 0) :
    ∃ (a : Fin q → ℝ) (a' : ℝ),
      (∀ i, 1 ≤ i → i < 50 →
        (fun z : ℂ => W i (4 + ρ * z) - P₀ i z - ∑ c, a c * P c i z - a' * E i z)
          =O[𝓝[≠] 0] fun z => z ^ m) ∧
      ∀ i, i = 0 ∨ i = 50 →
        (fun z : ℂ => W i (4 + ρ * z) - P₀ i z - ∑ c, a c * P c i z - a' * E i z)
          =O[𝓝[≠] 0] fun z => z ^ (m - 2) := by
  have hl : IsPoint 3 := .inr (.inl rfl)
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hp : (4 : ℂ) = ((pt 3 : ℤ) : ℂ) := by rw [show pt 3 = 4 from rfl]; norm_num
  -- the functions `1, ..., 49`
  obtain ⟨y, hy, hO⟩ := centre_span (by omega) (analyticAt_locMat hl.lt ρ)
    (fun j hj _ => isUnit_residue hl ρ hj)
    (fun i => meromorphicAt_line h hW hl ρ (i := i + 1) (by omega))
    ((isBigO_zero _ _).congr' ((eventually_centreRes h hW hl hρ').mono fun z hz => hz.symm)
      EventuallyEq.rfl)
    h₀.analyticAt (h₀.centreRes h hρ) (fun c => (hP c).analyticAt) (fun c => (hP c).centreRes h hρ)
    (U := U.map (fun x : ℝ => (x : ℂ)))
    fun v hv => hU v (numer_mulVec (l := 3) (by norm_num) ρ hv)
  set α : Fin q → ℂ := U.map (fun x : ℝ => (x : ℂ)) *ᵥ (y - fun i : Fin 49 => P₀ (i + 1) 0) with hα
  have hαr (c) : (α c).im = 0 := by
    rw [hα, mulVec, dotProduct, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : (y i).im = 0 := limit_real h hW hρ (i := i + 1) (by omega) ((tendsto_pi_nhds.1 hy) i)
    have h2 := h₀.real (i + 1) (by omega)
    rw [map_apply, Complex.im_ofReal_mul, Pi.sub_apply, Complex.sub_im, h1, h2, sub_zero,
      mul_zero]
  have hαc (c) : (((α c).re : ℝ) : ℂ) = α c := Complex.ext (by simp) (by simp [hαr c])
  -- the difference without `E`
  let V : ℕ → ℂ → ℂ := fun i z => W i (pt 3 + ρ * z) - P₀ i z - ∑ c, α c * P c i z
  have hSd (z : ℂ) (i : ℕ) (hz : ∀ c, DifferentiableAt ℂ (P c i) z) :
      DifferentiableAt ℂ (fun z => ∑ c, α c * P c i z) z :=
    DifferentiableAt.fun_sum fun c _ => (hz c).const_mul (α c)
  have hVr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i < 51, DifferentiableAt ℂ (V i) z ∧ rowRes S 3 ρ V i z =
      -rowRes S 3 ρ P₀ i z - ∑ c, α c * rowRes S 3 ρ (P c) i z := by
    filter_upwards [eventually_rowRes h hW hl hρ', h₀.eventually,
      (eventually_all (ι := Fin q)).2 fun c => (hP c).eventually] with z h1 h2 h3 i hi
    have h4 := (h1 i hi).1.fun_sub (h2 i hi)
    have h5 := hSd z i fun c => h3 c i hi
    refine ⟨h4.fun_sub h5, ?_⟩
    rw [rowRes_sub (U := fun i z => W i (pt 3 + ρ * z) - P₀ i z)
      (V := fun i z => ∑ c, α c * P c i z) h4 h5, rowRes_sub (U := fun i z => W i (pt 3 + ρ * z))
      (h1 i hi).1 (h2 i hi), (h1 i hi).2, rowRes_sum α (fun c => h3 c i hi), zero_sub]
  have hVo {i k : ℕ} (hi : i < 51) (h1 : rowRes S 3 ρ P₀ i =O[𝓝[≠] 0] fun z => z ^ k)
      (h2 : ∀ c, rowRes S 3 ρ (P c) i =O[𝓝[≠] 0] fun z => z ^ k) :
      rowRes S 3 ρ V i =O[𝓝[≠] 0] fun z => z ^ k :=
    (h1.neg_left.sub (IsBigO.fun_sum fun c _ => (h2 c).const_mul_left (α c))).congr'
      (hVr.mono fun z hz => (hz i hi).2.symm) EventuallyEq.rfl
  have hSm (i) (hi : i < 51) : AnalyticAt ℂ (fun z => ∑ c, α c * P c i z) 0 :=
    Finset.analyticAt_fun_sum _ fun c _ => analyticAt_const.mul ((hP c).analytic i hi)
  have hVm (i) (hi : i < 51) : MeromorphicAt (V i) 0 :=
    ((meromorphicAt_line h hW hl ρ hi).sub (h₀.analytic i hi).meromorphicAt).sub
      (hSm i hi).meromorphicAt
  have hV1 (i) (h1 : 1 ≤ i) (h2 : i < 50) : V i =O[𝓝[≠] 0] fun z => z ^ m := by
    have h3 := isBigO_pi.1 hO ⟨i - 1, by omega⟩
    refine h3.congr_left fun z => ?_
    simp [V, Finset.sum_apply, Nat.sub_add_cancel h1]
  -- the constant of the vertex
  obtain ⟨y₀, hy₀, -⟩ := order_first h hρ' hm (hVm 0 (by norm_num)) hV1
    (hVo (by norm_num) (h₀.rowRes_ends (.inl rfl)) fun c => (hP c).rowRes_ends (.inl rfl))
  have hy0r : y₀.im = 0 := by
    have h1 : DifferentiableAt ℂ (W 0) ((fun z : ℂ => (pt 3 : ℂ) + ρ * z) 0) := by
      have h2 := hW.differentiable_first (pt 3)
        (by simpa using (Int.cast_pos (R := ℝ)).2 hl.pos)
      rw [h.i₀] at h2
      simpa using h2
    have h2 : ContinuousAt (V 0) 0 :=
      ((h1.continuousAt.comp (f := fun z : ℂ => (pt 3 : ℂ) + ρ * z) (by fun_prop)).sub
        (h₀.analytic 0 (by norm_num)).continuousAt).sub (hSm 0 (by norm_num)).continuousAt
    rw [tendsto_nhds_unique hy₀ (h2.tendsto.mono_left nhdsWithin_le_nhds)]
    have h3 := hW.first 4 (by norm_num)
    rw [h.i₀] at h3
    have h4 : ((pt 3 : ℤ) : ℂ) + ρ * 0 = ((4 : ℝ) : ℂ) := by rw [← hp]; push_cast; ring
    simp only [V]
    rw [h4, h3, Complex.sub_im, Complex.sub_im, Complex.ofReal_im, h₀.real 0 (by norm_num),
      Complex.im_sum, Finset.sum_eq_zero fun c _ => ?_]
    · simp
    · rw [Complex.mul_im, hαr, (hP c).real 0 (by norm_num)]; simp
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, (a' : ℂ) = y₀ / E 0 0 := by
    refine ⟨(y₀ / E 0 0).re, Complex.ext (by simp) ?_⟩
    rw [Complex.ofReal_im, Complex.div_im, hy0r, hE.real 0 (by norm_num)]; simp
  -- the difference
  let D : ℕ → ℂ → ℂ := fun i z => V i z - a' * E i z
  have hDo {i k : ℕ} (hi : i < 51) (h1 : rowRes S 3 ρ V i =O[𝓝[≠] 0] fun z => z ^ k)
      (h2 : rowRes S 3 ρ E i =O[𝓝[≠] 0] fun z => z ^ k) :
      rowRes S 3 ρ D i =O[𝓝[≠] 0] fun z => z ^ k := by
    refine (h1.sub (h2.const_mul_left (a' : ℂ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hVr, hE.eventually] with z h3 h4
    rw [rowRes_sub (V := fun i z => a' * E i z) (h3 i hi).1 ((h4 i hi).const_mul _),
      rowRes_smul _ (h4 i hi)]
  have hDm (i) (hi : i < 51) : MeromorphicAt (D i) 0 :=
    (hVm i hi).sub (analyticAt_const.mul (hE.analytic i hi)).meromorphicAt
  have hD1 (i) (h1 : 1 ≤ i) (h2 : i < 50) : D i =O[𝓝[≠] 0] fun z => z ^ m :=
    (hV1 i h1 h2).sub ((hE.order h hρ (by omega) hE0 h1 h2).const_mul_left _)
  have hends {i} (hi : i = 0 ∨ i = 50) : rowRes S 3 ρ D i =O[𝓝[≠] 0] fun z => z ^ (m - 2) :=
    hDo (by omega) (hVo (by omega) (h₀.rowRes_ends hi) fun c => (hP c).rowRes_ends hi)
      (hE.rowRes_ends hi)
  have hD0 : D 0 =O[𝓝[≠] 0] fun z => z ^ (m - 2) := by
    obtain ⟨y₁, h1, h2⟩ := order_first h hρ' hm (hDm 0 (by norm_num)) hD1 (hends (.inl rfl))
    refine h2 (tendsto_nhds_unique h1 ((hy₀.sub (((hE.analytic 0 (by norm_num)
      ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul (a' : ℂ))).trans_eq ?_))
    rw [ha', div_mul_cancel₀ _ hE1, sub_self]
  have hD50 : D 50 =O[𝓝[≠] 0] fun z => z ^ (m - 2) :=
    order_last h hρ' (by omega) (hDm 50 (by norm_num)) hD0 (hends (.inr rfl))
  have hDe (i) (z : ℂ) : D i z =
      W i (4 + ρ * z) - P₀ i z - ∑ c, (((α c).re : ℝ) : ℂ) * P c i z - a' * E i z := by
    simp only [D, V, hαc, hp]
  refine ⟨fun c => (α c).re, a', fun i h1 h2 => (hD1 i h1 h2).congr_left (hDe i), ?_⟩
  rintro i (rfl | rfl)
  · exact hD0.congr_left (hDe 0)
  · exact hD50.congr_left (hDe 50)

end Solution

end QED.FourLoop.SetThree.Num.Final
end
