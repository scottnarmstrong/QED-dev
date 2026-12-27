/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FinalRows
public import QED.FourLoop.SetThree.Num.PathSystem
public import QED.Quadrature.ComplexSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The solutions of the limit system are meromorphic for `Re T > 0`

Let `F` be an admitted solution of the limit system (`Admissible`). The component `i₀` is the
restriction of a function that is holomorphic for `Re T > 0`, and the other components are
combinations of its derivatives, with rational functions of `T` as coefficients. So all components
are the values at real points of functions that are meromorphic for `Re T > 0`, also at the singular
points `1`, `4` and `16` of the system. These functions solve the system `pathRows` at the complex
points where the denominators are not zero.

* `RowChecks.exists_meromorphic`: the statement for lists with the checks `RowChecks`.
* `Final.exists_meromorphic`: the statement for the system of the `50` functions.
-/

@[expose] public section

open Set Polynomial
open QED.TwoLoop.VPUnit (rho)
open QED.Quadrature QED.Quadrature.ObservableMod QED.Quadrature.ComplexPanel
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.Quadrature.ComplexPanel.P2 (cev cev_cons)
open QED.FourLoop.QuenchedLoop.Num.Red (pv_nil pv_cons mon)

namespace QED.FourLoop.SetThree.Num

/-- **The continuation of a solution of the limit system**: the functions `W i` with `i < n` have
the values `F T i` at real points outside `sing`, and `W n` is the integral of `g` divided by `v`,
where `T = 4 / (1 - v²)`. They solve the system for `Re T > 0` where the denominators are not zero,
they are meromorphic for `Re T > 0`, and `W i₀` and `W n` have no singularities there. -/
structure Continued (S : SysData) (F : ℝ → Fin S.n → ℝ) (g : ℝ → ℝ) (W : ℕ → ℂ → ℂ) : Prop where
  eq : ∀ T : ℝ, 0 < T → T ∉ S.sing → ∀ i : Fin S.n, W i T = F T i
  first : ∀ T : ℝ, 0 < T → W S.i₀ T = g T
  real : ∀ T : ℝ, 0 < T → (W S.n T).im = 0
  integral : ∀ v : ℝ, 0 < v → v < 1 → ∫ u in (0 : ℝ)..v, rho u * g (4 / (1 - u ^ 2)) =
    v * (W S.n ((4 / (1 - v ^ 2) : ℝ) : ℂ)).re
  deriv : ∀ T : ℂ, 0 < T.re → (∀ i < S.n + 1, pev (S.pathRows.getD i ⟨[], []⟩).den T ≠ 0) →
    ∀ i < S.n + 1, HasDerivAt (W i) ((S.pathRows.getD i ⟨[], []⟩).rhs (fun j => W j T) T) T
  differentiable_first : ∀ T : ℂ, 0 < T.re → DifferentiableAt ℂ (W S.i₀) T
  differentiable_last : ∀ T : ℂ, 0 < T.re → DifferentiableAt ℂ (W S.n) T
  meromorphic : ∀ i ≤ S.n, ∀ T : ℂ, 0 < T.re → MeromorphicAt (W i) T

/-- The functions in the variable `z = T - c` at a centre `c`. -/
theorem Continued.meromorphic_shift {S : SysData} {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ}
    {W : ℕ → ℂ → ℂ} (h : Continued S F g W) {c : ℂ} (hc : 0 < c.re) {i : ℕ} (hi : i ≤ S.n) :
    MeromorphicAt (fun z => W i (z + c)) 0 := by
  have h1 : MeromorphicAt (W i) ((fun z : ℂ => z + c) 0) := by simpa using h.meromorphic i hi c hc
  exact h1.comp_analyticAt (g := fun z : ℂ => z + c) (by fun_prop)

namespace SysData.RowChecks

variable {S : SysData} {p r k : ℕ} {e : List ℕ} {B q eN : ℕ} {tab rows inv : List (List ℕ)}

/-- **An admitted solution is the restriction of meromorphic functions.** -/
theorem exists_meromorphic (H : S.RowChecks p r k e B q eN tab rows inv)
    (hc : S.coverTest e = true) (hl : e.length ≤ S.F.length)
    (hs : ∀ T ∈ S.sing, 0 < T → S.den k e 4 T = 0) {w : ℝ → Fin S.reduction.J → ℝ}
    {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ} (hF : S.reduction.Admissible w F g) :
    ∃ W : ℕ → ℂ → ℂ, Continued S F g W := by
  obtain ⟨G, hG, hg⟩ := hF.holo
  have hns {T : ℝ} (hT : 0 < T) (h : valAt r T (S.denP r k e) ≠ 0) : T ∉ S.sing := fun h' => by
    rw [valAt_den] at h; exact h (hs T h' hT)
  have hdet : (rowMat (S.denP r k e) (S.matP r k e) S.i₀).det ≠ 0 := fun h =>
    H.toRows.det_valAt r (by rw [h, map_zero])
  have hne {T : ℝ} (hT : 0 < T) (h : T ∉ S.sing) : valAt r T (S.denP r k e) ≠ 0 := by
    rw [valAt_den]; exact H.den_ne T hT h
  obtain ⟨W, h1, h2, h3, h4, h5, h6, h7⟩ := exists_solution_holo hG hg hdet (fun T hT hE => by
      refine (hF.deriv T hT (hns hT hE)).congr_deriv ?_
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← H.quotient hT (hns hT hE) i j, mul_div_cancel_left₀ _ hE])
    (fun T hT hE => hF.first T hT (hns hT hE)) (a := (r : ℝ)) (by exact_mod_cast H.pos)
    (hne (by exact_mod_cast H.pos) H.regular)
  refine ⟨W, fun T hT h i => h1 T hT (hne hT h) i, h2, h3, h4, fun T hT hden i hi => ?_,
    fun T hT => (h6 T hT).1, fun T hT => (h6 T hT).2, h7⟩
  have hE : valC r T (S.denP r k e) ≠ 0 := H.den_ne_zero hc hl fun i hi => by
    have := hden i (by omega); rwa [S.pathRows_lt hi] at this
  obtain ⟨h5, h6⟩ := h5 T hT hE
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · rw [S.pathRows_lt hi, rhs_rowA]
    refine (h5 ⟨i, hi⟩).congr_deriv (Finset.sum_congr rfl fun j _ => ?_)
    rw [H.quotC hE]
  · have h7 := hden S.n hi
    rw [S.pathRows_last] at h7 ⊢
    have e1 : pev S.rowK.den T = 3 * (T * (T * (T - 4))) := by
      simp only [pev, rowK, cev, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        List.foldr_cons, List.foldr_nil]
      push_cast; ring
    rw [e1] at h7
    have hT1 : T ≠ 0 := fun h => h7 (by rw [h]; ring)
    have hT4 : T - 4 ≠ 0 := fun h => h7 (by rw [h]; ring)
    refine (h6 (sub_ne_zero.1 hT4)).congr_deriv ?_
    rw [RowD.rhs, e1]
    simp [rowK, cev]
    field_simp
    ring

end SysData.RowChecks

namespace Final

private theorem cover : ((List.range 5).all fun l => ([3, 5, 0, 3, 1].getD l 0 == 0) ||
    (List.range 50).any fun i => decide (0 < (ae.getD i []).getD l 0)) = true := by
  decide +kernel

/-- **The admitted solutions of the system of the `50` functions** are the restrictions of functions
that are meromorphic for `Re T > 0`, also at `1`, `4` and `16`. -/
theorem exists_meromorphic {S : SysData} (h : IsFinal S) {w : ℝ → Fin S.reduction.J → ℝ}
    {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ} (hF : S.reduction.Admissible w F g) :
    ∃ W : ℕ → ℂ → ℂ, Continued S F g W := by
  refine (rowChecks h).exists_meromorphic ?_ (by rw [h.F]; decide) (fun T hT _ => ?_) hF
  · rw [SysData.coverTest, h.n, h.ae]
    exact cover
  · rw [h.sing] at hT
    have h4 : S.den 38346545160 [3, 5, 0, 3, 1] 4 T =
        38346545160 * (T ^ 3 * (T - 1) ^ 5 * (T - 4) ^ 3 * (T - 16)) := by
      simp only [SysData.den, h.F, fac, mon, pv_cons, pv_nil, ev_cons, ev_nil]
      push_cast
      ring
    rw [h4]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> norm_num

end Final

end QED.FourLoop.SetThree.Num

end
