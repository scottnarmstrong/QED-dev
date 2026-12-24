/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopLineVal
public import QED.DimReg.ThreeLoopPolyEval
import QED.DimReg.ThreeLoopFaceConv

/-!
# Lee–Pomeransky families given by the facets of the Newton polytope

Let `G = Σ c_α x ^ α` with natural coefficients. A *row* is a list `u = (μ, -m)` of `N + 1`
integers, and its *slack* at `(ν, d)` is `⟨μ, ν⟩ - m d / 2`. A row is valid if
`⟨μ, α⟩ ≥ m` for all exponents `α` of `G`. A `FacetFamily` lists valid rows that are complete:
if all slacks at a real point `(y, s)` are nonnegative, then `(y, s)` lies in the cone of the
vectors `(α, 1)`. It replaces the sector trees of `QED.DimReg.LineCont.LineFamily`.

* `FacetFamily.facet_relation`: for a valid row, the slack times the integral is a combination of
  integrals at `(ν + α, d + 2)`, with coefficients `(⟨μ, α⟩ - m) c_α ≥ 0`;
* `slack_shift`: the slacks do not decrease under these shifts.
-/

@[expose] public section

open Complex Filter Topology Set QED.DimReg QED.DimReg.Sector

namespace QED.DimReg.LineCont

variable {N : ℕ}

/-- `⟨μ, α⟩ - m` for the row `u = (μ, -m)`. -/
def rowNat (N : ℕ) (u : List ℤ) (a : List ℕ) : ℤ :=
  ∑ i : Fin N, u.getD i 0 * (a.getD i 0 : ℤ) + u.getD N 0

/-- The slack `⟨μ, ν⟩ - m d / 2` of the row `u = (μ, -m)` at `(ν, d)`. -/
noncomputable def slack (u : List ℤ) (ν : Fin N → ℂ) (d : ℂ) : ℂ :=
  ∑ i : Fin N, (u.getD i 0 : ℂ) * ν i + (u.getD N 0 : ℂ) * (d / 2)

/-- The exponent of a term, as a function. -/
def expFn (N : ℕ) (a : List ℕ) : Fin N → ℕ := fun k => a.getD k 0

/-- **The data of a Lee–Pomeransky family with a complete list of valid rows.** -/
structure FacetFamily (N : ℕ) where
  /-- The Lee–Pomeransky polynomial. -/
  G : NPoly
  /-- The rows `(μ, -m)`. -/
  U : List (List ℤ)
  /-- The direction in `ν`. -/
  w : Fin N → ℕ
  one_le_w : ∀ i, 1 ≤ w i
  /-- The direction in `d / 2`. -/
  h : ℕ
  one_le_h : 1 ≤ h
  /-- A bound for the degree of `G`. -/
  Lp : ℕ
  ne_nil : G ≠ []
  coeff_pos : ∀ t ∈ G, 1 ≤ t.2
  deg : ∀ t ∈ G, ∑ i : Fin N, t.1.getD i 0 ≤ Lp
  valid : ∀ u ∈ U, ∀ t ∈ G, 0 ≤ rowNat N u t.1
  zero_row : ∀ u ∈ U, u.getD N 0 = 0 →
    (∀ i : Fin N, 0 ≤ u.getD i 0) ∧ ∃ i : Fin N, 1 ≤ u.getD i 0
  slope : ∀ u ∈ U, 1 ≤ ∑ i : Fin N, u.getD i 0 * (w i : ℤ) + u.getD N 0 * h
  complete : ∀ (y : Fin N → ℝ) (s : ℝ),
    (∀ u ∈ U, 0 ≤ ∑ i : Fin N, (u.getD i 0 : ℝ) * y i + (u.getD N 0 : ℝ) * s) →
    ∃ t : Fin G.length → ℝ, (∀ j, 0 ≤ t j) ∧
      (∀ i : Fin N, y i = ∑ j, t j * ((G.get j).1.getD i 0 : ℝ)) ∧ s = ∑ j, t j

/-- **The slacks do not decrease**: a shift by `α` adds the integer `⟨μ, α⟩ - m`. -/
theorem slack_shift (u : List ℤ) (ν : Fin N → ℂ) (d : ℂ) (a : List ℕ) :
    slack u (natShift ν (expFn N a)) (d + 2) = slack u ν d + rowNat N u a := by
  simp only [slack, natShift, rowNat, expFn, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

/-- `x_b ∂_b P` as a list of monomials. -/
theorem mul_eval_diff_ofN (P : NPoly) (b : Fin N) (x : Fin N → ℝ) :
    x b * ZPoly.eval (ZPoly.diff b (ZPoly.ofN P)) x =
      (P.map fun t => ((t.1.getD b 0 : ℝ) * t.2) * mono t.1 x).sum := by
  induction P with
  | nil => simp [ZPoly.ofN, ZPoly.diff]
  | cons t P ih =>
    simp only [ZPoly.ofN, ZPoly.diff, List.map_cons, ZPoly.eval_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih]
    congr 1
    rw [ZPoly.mono_diffExp, mono, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    rcases Nat.eq_zero_or_pos (t.1.getD b 0) with h | h
    · rw [h]; simp
    · obtain ⟨k, hk⟩ : ∃ k, t.1.getD b 0 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
      simp only [hk, Nat.add_sub_cancel]
      push_cast
      ring

theorem polyEval_map (P : NPoly) (f : List ℕ × ℕ → ℤ) (x : Fin N → ℝ) :
    polyEval (P.map fun t => (f t, expFn N t.1)) x =
      (P.map fun t => (f t : ℝ) * mono t.1 x).sum := by
  simp [polyEval, monoEval, mono, expFn, Function.comp_def]

namespace FacetFamily

variable (F : FacetFamily N)

/-- The Lee–Pomeransky polynomial as a function. -/
noncomputable def g : (Fin N → ℝ) → ℝ := fun x => F.G.eval x

theorem mono_le_g {t : List ℕ × ℕ} (ht : t ∈ F.G) {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) :
    mono t.1 x ≤ F.g x := by
  refine (le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _) ?_).trans
    (ThreeLoop.term_le_npolyEval ht hx)
  exact_mod_cast F.coeff_pos t ht

theorem g_pos {x : Fin N → ℝ} (hx : x ∈ posOrthant N) : 0 < F.g x := by
  rw [mem_posOrthant] at hx
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ F.ne_nil
  exact (Finset.prod_pos fun i _ => pow_pos (hx i) _).trans_le
    (F.mono_le_g ht fun i => (hx i).le)

theorem measurable_g : Measurable F.g := (ThreeLoop.continuous_npolyEval F.G).measurable

/-- If the integral converges at `(ν, d)`, it converges at `(ν + α, d + 2)`. -/
theorem convergent_shift {ν : Fin N → ℂ} {d : ℂ} (h0 : LPConvergent F.g ν d)
    {t : List ℕ × ℕ} (ht : t ∈ F.G) : LPConvergent F.g (natShift ν (expFn N t.1)) (d + 2) := by
  refine MeasureTheory.Integrable.mono' h0.norm
    (measurable_lpIntegrand F.measurable_g _ _).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_posOrthant N)] with x hx
  have hg := F.g_pos hx
  have hx' := mem_posOrthant.1 hx
  have h2 : ((d + 2) / 2 : ℂ) = d / 2 + 1 := by ring
  have he : ‖lpIntegrand F.g ν (d + 2) x‖ = ‖lpIntegrand F.g ν d x‖ * (F.g x)⁻¹ := by
    rw [norm_lpIntegrand _ _ _ hx hg, norm_lpIntegrand _ _ _ hx hg, mul_assoc,
      ← Real.rpow_neg_one (F.g x), ← Real.rpow_add hg]
    congr 2
    simp only [add_re, re_ofNat]
    ring
  rw [lpIntegrand_natShift _ _ _ _ hx, norm_mul, he, norm_real, Real.norm_eq_abs]
  have hm : monoEval (expFn N t.1) x = mono t.1 x := rfl
  have h0m : 0 ≤ mono t.1 x := Finset.prod_nonneg fun i _ => pow_nonneg (hx' i).le _
  rw [hm, abs_of_nonneg h0m]
  calc mono t.1 x * (‖lpIntegrand F.g ν d x‖ * (F.g x)⁻¹)
      = ‖lpIntegrand F.g ν d x‖ * (mono t.1 x * (F.g x)⁻¹) := by ring
    _ ≤ ‖lpIntegrand F.g ν d x‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← div_eq_mul_inv, div_le_one hg]
        exact F.mono_le_g ht fun i => (hx' i).le
    _ = _ := mul_one _

/-- The right side of the facet relation, for a function `J` of the label and the dimension. -/
noncomputable def shiftSum (u : List ℤ) (J : (Fin N → ℂ) → ℂ → ℂ) (ν : Fin N → ℂ) (d : ℂ) : ℂ :=
  (F.G.map fun t => ((rowNat N u t.1 * t.2 : ℤ) : ℂ) * J (natShift ν (expFn N t.1)) (d + 2)).sum

/-- **The facet relation**, for any row `u` where the integral converges. -/
theorem facet_relation (u : List ℤ) (ν : Fin N → ℂ) (d : ℂ) (h0 : LPConvergent F.g ν d) :
    slack u ν d * lpIntegral F.g ν d = d / 2 * F.shiftSum u (lpIntegral F.g) ν d := by
  have hlow : ∀ b : Fin N, lowerAt (natShift ν (Pi.single b 1)) b = ν := fun b => by
    funext j
    by_cases hj : j = b
    · subst hj; simp [lowerAt, natShift]
    · simp [lowerAt, natShift, hj]
  have hzero : natShift ν (0 : Fin N → ℕ) = ν := by funext j; simp [natShift]
  have hsingle : ∀ (b : Fin N) (c : ℤ) (x : Fin N → ℝ),
      polyEval [(c, Pi.single b 1)] x = c * x b := fun b c x => by
    simp only [polyEval, monoEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rw [Finset.prod_eq_single b (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have h := lpIntegral_annihilator (G := F.g)
    (G' := fun b x => ZPoly.eval (ZPoly.diff b (ZPoly.ofN F.G)) x)
    (fun x hx => F.g_pos hx)
    (fun b x _ => by
      simpa only [ZPoly.eval_ofN, g] using ZPoly.hasDerivAt_eval_update (ZPoly.ofN F.G) x b)
    (fun b => [(u.getD b 0, Pi.single b 1)]) [(-u.getD N 0, 0)]
    (F.G.map fun t => (rowNat N u t.1 * t.2, expFn N t.1))
    (fun b => F.G.map fun t => (u.getD b 0 * (t.1.getD b 0 * t.2 : ℕ), expFn N t.1))
    (fun x _ => by
      simp only [hsingle, mul_assoc, mul_eval_diff_ofN, polyEval_map, g, NPoly.eval]
      have hq : polyEval [(-u.getD N 0, (0 : Fin N → ℕ))] x = -(u.getD N 0 : ℝ) := by
        simp [polyEval, monoEval]
      rw [hq]
      induction F.G with
      | nil => simp
      | cons t P ih =>
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih, rowNat]
        push_cast
        have hs : ∑ b : Fin N, (u.getD b 0 : ℝ) * ((t.1.getD b 0 : ℝ) * (t.2 * mono t.1 x)) =
            (∑ b : Fin N, (u.getD b 0 : ℝ) * (t.1.getD b 0 : ℝ)) * (t.2 * mono t.1 x) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [hs]
        ring)
    (fun b x _ => by
      rw [hsingle, mul_assoc, mul_eval_diff_ofN, polyEval_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      push_cast
      ring) ν d
    (fun b t ht => by
      obtain rfl := List.mem_singleton.1 ht
      rw [hlow]; exact h0)
    (fun t ht => by
      obtain rfl := List.mem_singleton.1 ht
      rw [hzero]; exact h0)
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact F.convergent_shift h0 hs)
    (fun b t ht => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact F.convergent_shift h0 hs)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlow, hzero,
    Pi.single_eq_same, Nat.cast_one, add_sub_cancel_right, List.map_map, Function.comp_def] at h
  rw [← Finset.sum_mul] at h
  simp only [slack, shiftSum]
  push_cast at h ⊢
  linear_combination h

end FacetFamily

end QED.DimReg.LineCont
