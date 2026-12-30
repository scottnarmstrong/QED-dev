/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowStoredEnds
public import QED.FourLoop.Passage.RowLimit
import QED.FourLoop.Passage.RowSingularPoints

/-! # Transport on finite and infinite end charts with explicit columns -/

@[expose] public section

namespace QED.FourLoop.GroupV.LegsGraded.Feed478

open Finset Filter Topology Matrix Set
open QED.FourLoop.Passage QED.FourLoop.Passage.Leg

/-- Reindex an ordinary solution by adding its unique order-zero slot. -/
theorem zeroOrderSolution {N : ℕ} {S : List Col} {G : ℝ → Fin N → ℝ}
    (h : Solution (fun i : Fin N => evp (eqLead S i)) (fun i j => evp (eqCoef S i j)) G) :
    Solution (eqE S) (eqM S) (fun x (j : Ord fun _ : Fin N => 0) => G x j.1) := by
  let H := fun x (j : Ord fun _ : Fin N => 0) => G x j.1
  have hs (x : ℝ) (hx : 0 < x) : AnalyticAt ℝ H x :=
    analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp (h.smooth x hx) j.1
  refine ⟨hs, fun x hx j => ?_⟩
  have h₁ := (hasDerivAt_pi.mp ((hs x hx).differentiableAt.hasDerivAt) j).deriv
  have h₂ := (hasDerivAt_pi.mp ((h.smooth x hx).differentiableAt.hasDerivAt) j.1).deriv
  have hd : deriv H x j = deriv G x j.1 := h₁.symm.trans h₂
  change eqE S j x * deriv H x j = ∑ k, eqM S j k x * H x k
  rw [hd, Fintype.sum_sigma]
  simpa only [eqE, eqM, H, sum_const, card_univ, Fintype.card_fin, zero_add, one_nsmul]
    using h.eqn x hx j.1

private theorem differentiable_pair {ι : Type*} [Fintype ι] {u v : ℝ → ι → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun t => u t ⬝ᵥ v t) x :=
  (HasDerivAt.fun_sum fun j _ =>
    ((hasDerivAt_pi.mp hu.hasDerivAt j).mul (hasDerivAt_pi.mp hv.hasDerivAt j))).differentiableAt

/-- Finite end-chart limits exist and their difference is covered by the residual charge. -/
theorem finiteEndTransport {N : ℕ} {S : List Col} {Bs : List Block} {a b : ℝ}
    {F : ℝ → Ord (fun _ : Fin N => 0) → ℝ} {β : Ord (fun _ : Fin N => 0) → ℝ}
    {bad : Finset ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hS : incrs S = true) (hc : Coeffs (eqE (N := N) S) (eqM S) bad)
    (hF : Solution (eqE S) (eqM S) F)
    (h : ∀ B ∈ Bs, B.FinOk S (fun _ : Fin N => 0) ∧ B.FinPow)
    (hgeom : ∀ x ∈ Ioo a b, ∀ B ∈ Bs,
      |B.L.z x| ≤ 1 ∧ Off B.s B.a B.L.es.length (B.L.z x))
    (hβ : ∀ x ∈ Ioo a b, ∀ j, |F x j| ≤ β j) :
    ∃ L R : ℝ,
      Tendsto (fun x => finRow Bs S (fun _ => 0) x ⬝ᵥ F x) (𝓝[>] a) (𝓝 L) ∧
      Tendsto (fun x => finRow Bs S (fun _ => 0) x ⬝ᵥ F x) (𝓝[<] b) (𝓝 R) ∧
      |L - R| ≤ (∑ j, finErr Bs * β j) * (b - a) := by
  let φ := fun x => finRow Bs S (fun _ => 0) x ⬝ᵥ F x
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt φ (deriv φ x) x :=
    (differentiable_pair (hasDerivAt_finRow fun B hB => (hgeom x hx B hB).2).differentiableAt
      (hF.smooth x (ha.trans_lt hx.1)).differentiableAt).hasDerivAt
  have hr (x : ℝ) (hx : x ∈ Ioo a b) : |deriv φ x| ≤ ∑ j, finErr Bs * β j := by
    refine abs_le_of_hasDerivAt_off_finite isOpen_Ioo bad.finite_toSet hd
      (continuousOn_const (c := ∑ j, finErr Bs * β j)) ?_ hx
    intro t ht hbad
    have h0 := ha.trans_lt ht.1
    have hne := fun j => hc.ne j t h0 hbad
    have hz := fun B hB => (hgeom t ht B hB).2
    have hx' := fun B hB => (hgeom t ht B hB).1
    have ht' := hF.hasDerivAt_row h0 hne (hasDerivAt_finRow (S := S) hz)
    rw [(hd t ht).unique ht']
    exact abs_dot_le
      (abs_finRow_residual_le h hx' hz (leadMat_mul_eq hS (fun j => hne ⟨j, 0⟩))) (hβ t ht)
  obtain ⟨L, hL⟩ := exists_tendsto_right hab hd hr
  obtain ⟨R, hR⟩ := exists_tendsto_left hab hd hr
  refine ⟨L, R, hL, hR, ?_⟩
  simpa only [abs_sub_comm L R] using abs_sub_le_of_limits hab hd hr hL hR

/-- The decreasing residual on the far chart bounds its difference from the limiting value. -/
theorem farEndTransport {N : ℕ} {S : List Col} {Bs : List (Block × ℕ)} {a : ℝ}
    {F : ℝ → Ord (fun _ : Fin N => 0) → ℝ} {β : Ord (fun _ : Fin N => 0) → ℝ}
    {d : Ord (fun _ : Fin N => 0) → ℤ} {bad : Finset ℝ}
    (ha : 1 ≤ a) (hS : incrs S = true) (hc : Coeffs (eqE (N := N) S) (eqM S) bad)
    (hF : Solution (eqE S) (eqM S) F)
    (h : ∀ B ∈ Bs, B.1.FarOk S (fun _ : Fin N => 0) ∧ B.1.FarPow B.2)
    (hex : ∀ B ∈ Bs, ∀ j, d j ≤ B.1.expo B.2 j)
    (hgeom : ∀ B ∈ Bs, (B.1.L.Q : ℝ) ≤ B.1.L.R * a)
    (hβ : ∀ x > a, ∀ j, |F x j| ≤ β j * x ^ d j) :
    ∃ R : ℝ, Tendsto (fun x => farRow Bs S (fun _ => 0) x ⬝ᵥ F x) atTop (𝓝 R) ∧
      |farRow Bs S (fun _ => 0) a ⬝ᵥ F a - R| ≤ (∑ j, farErr Bs j * β j) / a := by
  let φ := fun x => farRow Bs S (fun _ => 0) x ⬝ᵥ F x
  let C : ℝ := ∑ j, farErr Bs j * β j
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt φ (deriv φ x) x :=
    (differentiable_pair (hasDerivAt_farRow (fun B hB => (h B hB).1) hx).differentiableAt
      (hF.smooth x hx).differentiableAt).hasDerivAt
  have hr (x : ℝ) (hx : x ∈ Ioi a) : |deriv φ x| ≤ C / x ^ 2 := by
    refine abs_le_of_hasDerivAt_off_finite (b := fun t => C / t ^ 2) isOpen_Ioi bad.finite_toSet
      (fun t ht => hd t (ha0.trans ht)) ?_ ?_ hx
    · exact continuousOn_const.div (continuous_pow 2).continuousOn
        (fun t ht => pow_ne_zero _ (ha0.trans ht).ne')
    · intro t ht hbad
      have ht0 := ha0.trans ht
      have hne := fun j => hc.ne j t ht0 hbad
      have ht' := hF.hasDerivAt_row ht0 hne
        (hasDerivAt_farRow (S := S) (fun B hB => (h B hB).1) ht0)
      rw [(hd t ht0).unique ht']
      refine (abs_dot_le (abs_farRow_residual_le h hex (ha.trans ht.le) ?_
        (leadMat_mul_eq hS (fun j => hne ⟨j, 0⟩))) (hβ t ht)).trans_eq ?_
      · exact fun B hB => (hgeom B hB).trans (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _))
      · unfold dotProduct C
        rw [sum_div]
        refine sum_congr rfl fun j _ => ?_
        have hj : t ^ d j ≠ 0 := (zpow_pos ht0 _).ne'
        field_simp
  obtain ⟨R, hR⟩ := exists_tendsto_atTop ha0 (fun x hx => hd x (ha0.trans hx)) hr
  exact ⟨R, hR, abs_sub_le_far ha0 (fun x hx => hd x (ha0.trans hx)) hr
    ((hd a ha0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hR⟩

end QED.FourLoop.GroupV.LegsGraded.Feed478
