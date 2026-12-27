/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetPoleVal
public import QED.DimReg.WeightLine

/-!
# Orders of the poles at `d = 4`, uniformly in masses

The exponents and rows are those of a fixed facet family `F`; the coefficients `c x` and the
dimension `y x` are functions of a parameter `x`, for example `x = (T, d)` with the squared mass
`T` of a photon. If along a filter `y → 4` through irrational dimensions and the coefficients stay
between two positive bounds, then the bound of `FacetPole.isBigO_of_table` holds along this filter
(`Params.isBigO_normJ`). For `x = (T, d) → (T₀, 4)` it is locally uniform in `T`.
-/

@[expose] public section

open Complex Filter Topology Asymptotics Set MeasureTheory
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.LineCont.FacetPole

namespace QED.DimReg.LineCont.WeightFamily

variable {N : ℕ}

/-- **Coefficients and dimension as functions of a parameter `x`**, along a filter `L`. -/
structure Params (F : FacetFamily N) {X : Type*} (L : Filter X) where
  /-- The coefficients. -/
  c : X → List ℕ → ℝ
  pos : ∀ x, ∀ t ∈ F.G, 0 < c x t.1
  /-- The dimension. -/
  y : X → ℂ
  tendsto : Tendsto y L (𝓝 4)
  irr : ∀ᶠ x in L, Irr (y x)
  /-- The lower bound for the coefficients. -/
  δ : ℝ
  /-- The upper bound for the coefficients. -/
  C : ℝ
  δ_pos : 0 < δ
  C_pos : 0 < C
  lower : ∀ᶠ x in L, ∀ t ∈ F.G, δ * t.2 ≤ c x t.1
  upper : ∀ᶠ x in L, ∀ t ∈ F.G, c x t.1 ≤ C * t.2

namespace Params

variable {F : FacetFamily N} {X : Type*} {L : Filter X} (A : Params F L)

/-- The family with the coefficients at `x`. -/
def fam (x : X) : WeightFamily N := ⟨F, A.c x, A.pos x⟩

/-- The continued integral at the label `n` and the dimension `y x + 2 j`, with its Gamma
factor. -/
noncomputable def normJ (n : Fin N → ℤ) (j : ℕ) (x : X) : ℂ :=
  (Gamma (F.topS n j (A.y x)))⁻¹ * (A.fam x).Jline n (A.y x + 2 * j) 0

theorem isBigO_one_of_continuous {f : ℂ → ℂ} (hf : ContinuousAt f 4) :
    (fun x => f (A.y x)) =O[L] fun _ => (1 : ℂ) :=
  (hf.tendsto.comp A.tendsto).isBigO_one ℂ

/-- A power with an exponent between two others is at most their sum. -/
theorem rpow_le_add {a s s₁ s₂ : ℝ} (ha : 0 < a) (h1 : s₁ ≤ s) (h2 : s ≤ s₂) :
    a ^ s ≤ a ^ s₁ + a ^ s₂ := by
  rcases le_total 1 a with h | h
  · exact (Real.rpow_le_rpow_of_exponent_le h h2).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ha.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge ha h h1).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ha.le _))

/-- If all slacks at `d = 4` are positive, the integrals are bounded, uniformly in the
coefficients. -/
theorem isBigO_lpIntegral {n : Fin N → ℤ} {j : ℕ} (h : ∀ u ∈ F.U, 1 ≤ slack4 N u n j) :
    (fun x => lpIntegral (A.fam x).g (fun i => (n i : ℂ)) (A.y x + 2 * j)) =O[L]
      fun _ => (1 : ℂ) := by
  let ν : Fin N → ℂ := fun i => (n i : ℂ)
  obtain ⟨r, hr, hs⟩ := LineCont.exists_small F.U (fun u => |((u.getD N 0 : ℤ) : ℝ)|)
    (fun u => (slack4 N u n j : ℝ)) (fun u _ => abs_nonneg _)
    (fun u hu => by have := h u hu; exact_mod_cast this)
  -- convergence at the two ends of an interval of real dimensions
  have hconv : ∀ e : ℝ, |e| ≤ 2 * r → LPConvergent F.g ν ((4 + e : ℝ) + 2 * j) := fun e he => by
    refine F.lpConvergent_of_slack fun u hu => ?_
    rw [FacetFamily.slack_eq]
    have h1 := hs u hu
    have h2 := neg_abs_le ((u.getD N 0 : ℝ) * (e / 2))
    have h3 : |(u.getD N 0 : ℝ) * (e / 2)| ≤ r * |(u.getD N 0 : ℝ)| := by
      rw [abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_div, abs_two]; linarith
    have h4 : ((slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((((4 + e : ℝ) : ℂ) - 4) / 2)).re =
        slack4 N u n j + (u.getD N 0 : ℝ) * (e / 2) := by
      rw [show ((slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((((4 + e : ℝ) : ℂ) - 4) / 2)) =
        ((slack4 N u n j + (u.getD N 0 : ℝ) * (e / 2) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    rw [h4]
    linarith
  have hm := hconv (-(2 * r)) (by rw [abs_neg, abs_of_pos (by linarith)])
  have hp := hconv (2 * r) (by rw [abs_of_pos (by linarith)])
  let B : ℝ := (∫ x in posOrthant N, ‖lpIntegrand F.g ν ((4 + -(2 * r) : ℝ) + 2 * j) x‖) +
    ∫ x in posOrthant N, ‖lpIntegrand F.g ν ((4 + 2 * r : ℝ) + 2 * j) x‖
  have hy : Tendsto (fun x => (A.y x).re) L (𝓝 4) := by
    have := (continuous_re.tendsto 4).comp A.tendsto
    rwa [show (4 : ℂ).re = 4 from rfl] at this
  have hnear : ∀ᶠ x in L, |(A.y x).re - 4| < 2 * r := by
    have := hy.sub_const 4
    rw [sub_self] at this
    simpa using (this.abs.eventually_lt_const (u := 2 * r) (by simpa using hr))
  let q (x : X) : ℝ := -((A.y x + 2 * j).re / 2)
  have hq : Tendsto q L (𝓝 (-((4 + 2 * j) / 2))) := by
    have : ∀ x, q x = -(((A.y x).re + 2 * j) / 2) := fun x => by simp [q]
    rw [show q = _ from funext this]
    exact ((hy.add_const _).div_const _).neg
  have hc : Tendsto (fun x => (A.δ ^ q x + A.C ^ q x) * B) L
      (𝓝 ((A.δ ^ (-((4 + 2 * j) / 2) : ℝ) + A.C ^ (-((4 + 2 * j) / 2) : ℝ)) * B)) :=
    ((tendsto_const_nhds.rpow hq (Or.inl A.δ_pos.ne')).add
      (tendsto_const_nhds.rpow hq (Or.inl A.C_pos.ne'))).mul_const _
  refine IsBigO.trans ?_ (hc.isBigO_one ℂ)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hnear, A.lower, A.upper] with x hx hl hu
  have hd : (4 + -(2 * r) : ℝ) ≤ (A.y x).re ∧ (A.y x).re ≤ 4 + 2 * r := by
    have := abs_lt.1 hx; constructor <;> linarith
  have hle : ∀ z ∈ posOrthant N, ‖lpIntegrand (A.fam x).g ν (A.y x + 2 * j) z‖ ≤
      (A.δ ^ q x + A.C ^ q x) * (‖lpIntegrand F.g ν ((4 + -(2 * r) : ℝ) + 2 * j) z‖ +
        ‖lpIntegrand F.g ν ((4 + 2 * r : ℝ) + 2 * j) z‖) := fun z hz => by
    refine ((A.fam x).norm_lpIntegrand_le A.δ_pos hl hu ν _ hz).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (Real.rpow_nonneg A.δ_pos.le _)
      (Real.rpow_nonneg A.C_pos.le _))
    have hg := F.g_pos hz
    change ‖lpIntegrand F.g ν (A.y x + 2 * j) z‖ ≤ _
    rw [norm_lpIntegrand _ _ _ hz hg, norm_lpIntegrand _ _ _ hz hg,
      norm_lpIntegrand _ _ _ hz hg, ← mul_add, add_comm (F.g z ^ _)]
    refine mul_le_mul_of_nonneg_left (rpow_le_add hg ?_ ?_)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mem_posOrthant.1 hz i).le _)
    · simp only [add_re, mul_re, ofReal_re, natCast_re, natCast_im, re_ofNat, im_ofNat]
      linarith [hd.2]
    · simp only [add_re, mul_re, ofReal_re, natCast_re, natCast_im, re_ofNat, im_ofNat]
      linarith [hd.1]
  have hint := (hm.norm.add hp.norm).const_mul (A.δ ^ q x + A.C ^ q x)
  have h1 := norm_integral_le_of_norm_le hint
    ((ae_restrict_mem (measurableSet_posOrthant N)).mono hle)
  rw [one_mul]
  refine (h1.trans_eq ?_).trans (le_abs_self _)
  rw [integral_const_mul]
  congr 1
  exact integral_add hm.norm hp.norm

/-- **The facet relations of the normalized integrals**, without a slack for the total degree. -/
theorem normJ_relation {u : List ℤ} (hu : u ∈ F.U) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) (j : ℕ) :
    ∃ T : List (List ℕ × (X → ℂ)),
      (∀ t ∈ T, t.1 ∈ F.G.map Prod.fst ∧ t.2 =O[L] fun _ => (1 : ℂ)) ∧
      ∀ᶠ x in L, (if FacetFamily.isDeg N F.Lp u then 1 else
          (slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((A.y x - 4) / 2)) * A.normJ n j x =
        (T.map fun t => (rowNat N u t.1 : ℂ) * t.2 x * A.normJ (raise n t.1) (j + 1) x).sum := by
  let r (t : List ℕ × ℕ) : ℕ := F.Lp - ∑ i : Fin N, t.1.getD i 0
  let o : ℕ := if FacetFamily.isDeg N F.Lp u then 1 else 0
  let Q (t : List ℕ × ℕ) (d : ℂ) : ℂ := ∏ i ∈ Finset.range (r t - o), (F.topS n j d + (i + o : ℕ))
  have hQ (t : List ℕ × ℕ) : Continuous (Q t) := by
    simp only [Q, FacetFamily.topS]; fun_prop
  refine ⟨F.G.map fun t => (t.1, fun x => (A.y x + 2 * j) / 2 * A.c x t.1 * Q t (A.y x)), ?_, ?_⟩
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    refine ⟨List.mem_map_of_mem ht', ?_⟩
    have h1 : (fun x => (A.y x + 2 * j) / 2) =O[L] fun _ => (1 : ℂ) :=
      A.isBigO_one_of_continuous (f := fun d => (d + 2 * j) / 2) (by fun_prop)
    have h2 : (fun x => (A.c x t'.1 : ℂ)) =O[L] fun _ => (1 : ℂ) := by
      refine IsBigO.of_bound (A.C * t'.2) ?_
      filter_upwards [A.upper] with x hx
      rw [norm_real, Real.norm_of_nonneg (A.pos x t' ht').le, norm_one, mul_one]
      exact hx t' ht'
    have h3 := A.isBigO_one_of_continuous (hQ t').continuousAt
    simpa using (h1.mul h2).mul h3
  filter_upwards [A.irr] with x hi
  have hd := FacetFamily.irr_add j hi
  have hrel := (A.fam x).slack_mul_Jline_zero u hn hd
  change _ = _ * (F.G.map fun t => (rowNat N u t.1 : ℂ) * (A.c x t.1 : ℂ) * _).sum at hrel
  set d := A.y x with hdx
  have hterm : ∀ t ∈ F.G, A.normJ (raise n t.1) (j + 1) x =
      (Gamma (F.topS n j d + (r t : ℕ)))⁻¹ *
        (A.fam x).Jline (fun i => n i + (t.1.getD i 0 : ℤ)) (d + 2 * j + 2) 0 := fun t ht => by
    rw [normJ, ← hdx, F.topS_raise n j d t.1 (F.deg t ht)]
    congr 2
    push_cast
    ring
  rw [List.map_map]
  by_cases hD : FacetFamily.isDeg N F.Lp u = true
  · have hD' := hD
    simp only [FacetFamily.isDeg, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      decide_eq_true_eq,
      true_implies] at hD'
    have hs : slack u (fun i => (n i : ℂ)) (d + 2 * j) = F.topS n j d := by
      simp only [slack, FacetFamily.topS, hD'.1, hD'.2]
      push_cast
      simp only [neg_mul, one_mul, Finset.sum_neg_distrib]
      ring
    have h0 : F.topS n j d ≠ 0 := by
      have := F.nonRes_of_pos hn hd u hu 0
      rwa [hs, Nat.cast_zero, neg_zero] at this
    rw [hs] at hrel
    rw [ite_eq_left hD, one_mul]
    refine mul_left_cancel₀ h0 ?_
    rw [normJ, ← hdx, mul_left_comm, hrel, ← mul_assoc, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply]
    rw [hterm t ht]
    have hrow : rowNat N u t.1 = r t := by
      have := F.deg t ht
      simp only [rowNat, hD'.1, hD'.2, r]
      push_cast [Nat.cast_sub this]
      simp only [neg_mul, one_mul, Finset.sum_neg_distrib]
      ring
    rcases Nat.eq_zero_or_pos (r t) with h | h
    · rw [hrow, h]; simp
    · obtain ⟨m, hm⟩ : ∃ m, r t = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
      have hg := FacetFamily.inv_Gamma_shift (F.topS n j d) (r t)
      rw [hm, Finset.prod_range_succ'] at hg
      have hQt : Q t d = ∏ i ∈ Finset.range m, (F.topS n j d + ((i + 1 : ℕ) : ℂ)) := by
        simp only [Q, o, hD, ite_true, hm, Nat.add_sub_cancel]
      rw [hg, hQt, hm]
      push_cast
      ring
  · rw [ite_eq_right hD, ← FacetFamily.slack_eq, normJ, ← hdx, mul_left_comm, hrel, ← mul_assoc,
      ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply]
    rw [hterm t ht, FacetFamily.inv_Gamma_shift (F.topS n j d) (r t)]
    have hQt : Q t d = ∏ i ∈ Finset.range (r t), (F.topS n j d + (i : ℂ)) := by
      simp [Q, o, hD]
    rw [hQt]
    ring

theorem isBigO_normJ_base {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {j : ℕ}
    (h : ∀ u ∈ F.U, 1 ≤ slack4 N u n j) : A.normJ n j =O[L] fun _ => (1 : ℂ) := by
  have h1 := A.isBigO_one_of_continuous (F.continuous_inv_Gamma_topS n j).continuousAt
  refine ((h1.mul (A.isBigO_lpIntegral h)).congr' ?_ (by simp))
  have hpos : ∀ᶠ d in 𝓝 (4 : ℂ), ∀ u ∈ F.U, 0 < (slack u (fun i => (n i : ℂ)) (d + 2 * j)).re := by
    refine (eventually_all_finite F.U.finite_toSet).2 fun u hu => ?_
    have hs : Continuous fun d : ℂ => (slack u (fun i => (n i : ℂ)) (d + 2 * j)).re := by
      unfold slack; fun_prop
    refine hs.continuousAt.eventually_const_lt ?_
    have := h u hu
    beta_reduce
    rw [FacetFamily.slack_eq]
    simp only [sub_self, zero_div, mul_zero, add_zero, intCast_re]
    exact_mod_cast this
  filter_upwards [A.tendsto.eventually hpos, A.irr] with x hx hi
  rw [normJ, (A.fam x).Jline_zero_eq_lpIntegral hn (FacetFamily.irr_add j hi)
    ((A.fam x).lpConvergent (F.lpConvergent_of_slack hx))]

/-- **The bound for the poles, uniformly in the coefficients**: if the table `P` passes the check
for the rows and exponents of `F`, the integral at a positive label whose state has the entry `p`
is `O((d - 4) ^ (-p))` along the filter `L`. -/
theorem isBigO_normJ {P : List ℤ → Option (ℕ × ℕ)}
    (hP : ∀ v p k, P v = some (p, k) →
      stepOk N F.U (FacetFamily.isDeg N F.Lp) (F.G.map Prod.fst) P v p k = true)
    {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {j p k : ℕ} (h : P (state F.U n j) = some (p, k)) :
    A.normJ n j =O[L] fun x => ((A.y x - 4)⁻¹) ^ p := by
  refine isBigO_of_table A.tendsto ?_ ?_ (fun n j hn => A.isBigO_normJ_base hn)
    (fun u hu n j hn => A.normJ_relation hu hn j) hP hn h
  · filter_upwards [A.irr] with x hx h4
    exact hx 4 (by simpa using h4)
  · intro u hu a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact F.valid u hu t ht

end Params

end QED.DimReg.LineCont.WeightFamily
