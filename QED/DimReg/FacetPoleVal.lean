/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FacetPole
public import QED.DimReg.FacetProjective

/-!
# Orders of the poles at `d = 4` of the continued integrals of a facet family

`FacetFamily.normJ n j d` is the continued Lee–Pomeransky integral at the positive label `n` and
the dimension `d + 2 j`, divided by `Γ(Lp (d + 2 j) / 2 - |n|)`. The facet relations of
`FacetFamily.slack_mul_Jline_zero` and the convergence theorem give the hypotheses of
`FacetPole.isBigO_of_table`:

* `FacetFamily.isBigO_normJ`: if a table passes the check `FacetPole.stepOk`, then
  `normJ n j d = O((d - 4) ^ (-p))` for irrational `d → 4`, with `p` the entry of the state of `n`.
-/

@[expose] public section

open Complex Filter Topology Asymptotics Set
open QED.DimReg.TwoLoopSESector (Irr)
open QED.DimReg.LineCont.FacetPole

namespace QED.DimReg.LineCont.FacetFamily

variable {N : ℕ} (F : FacetFamily N)

/-- Irrational dimensions near `4`. -/
noncomputable def irr4 : Filter ℂ := 𝓝[{d : ℂ | Irr d}] 4

/-- The argument `Lp (d + 2 j) / 2 - |n|` of the Gamma function. -/
noncomputable def topS (n : Fin N → ℤ) (j : ℕ) (d : ℂ) : ℂ :=
  F.Lp * ((d + 2 * j) / 2) - ∑ i, (n i : ℂ)

/-- The continued integral at the label `n` and the dimension `d + 2 j`, with its Gamma factor. -/
noncomputable def normJ (n : Fin N → ℤ) (j : ℕ) (d : ℂ) : ℂ :=
  (Gamma (F.topS n j d))⁻¹ * F.Jline n (d + 2 * j) 0

/-- The row of the total degree. -/
def isDeg (N Lp : ℕ) (u : List ℤ) : Bool :=
  (List.finRange N).all (fun i => decide (u.getD i 0 = -1)) && decide (u.getD N 0 = Lp)

theorem irr4_id : Tendsto id irr4 (𝓝 4) := nhdsWithin_le_nhds

theorem eventually_irr : ∀ᶠ d in irr4, Irr d := self_mem_nhdsWithin

theorem irr_add (j : ℕ) {d : ℂ} (hd : Irr d) : Irr (d + 2 * j) := by
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    have h := ih.add_two
    rwa [show d + 2 * ((j + 1 : ℕ) : ℂ) = d + 2 * j + 2 by push_cast; ring]

theorem isBigO_one_of_continuous {f : ℂ → ℂ} (hf : ContinuousAt f 4) :
    f =O[irr4] fun _ => (1 : ℂ) :=
  (hf.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ

/-- The slack near `d = 4`. -/
theorem slack_eq (u : List ℤ) (n : Fin N → ℤ) (j : ℕ) (d : ℂ) :
    slack u (fun i => (n i : ℂ)) (d + 2 * j) =
      (slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((d - 4) / 2) := by
  simp only [slack, slack4]
  push_cast
  ring

/-- `1 / Γ(s) = s (s + 1) ⋯ (s + r - 1) / Γ(s + r)`. -/
theorem inv_Gamma_shift (s : ℂ) (r : ℕ) :
    (Gamma s)⁻¹ = (∏ i ∈ Finset.range r, (s + i)) * (Gamma (s + r))⁻¹ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ih, Finset.prod_range_succ, mul_assoc]
    congr 1
    have h := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + r)
    rw [h]
    push_cast
    ring_nf

theorem continuous_inv_Gamma_topS (n : Fin N → ℤ) (j : ℕ) :
    Continuous fun d => (Gamma (F.topS n j d))⁻¹ :=
  Complex.differentiable_one_div_Gamma.continuous.comp (by unfold topS; fun_prop)

/-- If all slacks at `d = 4` are positive, the integral is bounded near `d = 4`. -/
theorem isBigO_normJ_base {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {j : ℕ}
    (h : ∀ u ∈ F.U, 1 ≤ slack4 N u n j) : F.normJ n j =O[irr4] fun _ => (1 : ℂ) := by
  have hν (l : ℂ) : lineNu (fun _ => 0) n l = fun i => (n i : ℂ) := by
    funext i; simp [lineNu]
  have hD (l : ℂ) : lineD 1 (4 + 2 * j) l = 4 + 2 * l + 2 * j := by
    simp only [lineD]; push_cast; ring
  have ha := F.analyticAt_lpIntegral_line (fun _ => 0) 1 n (4 + 2 * j) (l₀ := 0) fun u hu => by
    rw [hν, hD, mul_zero, add_zero, slack_eq]
    have := h u hu
    simp only [sub_self, zero_div, mul_zero, add_zero, intCast_re]
    exact_mod_cast this
  have hc : ContinuousAt (fun d : ℂ => lpIntegral F.g (fun i => (n i : ℂ)) (d + 2 * j)) 4 := by
    have h1 : ContinuousAt (fun d : ℂ => (d - 4) / 2) 4 := by fun_prop
    have h2 := ContinuousAt.comp_of_eq ha.continuousAt h1 (by norm_num)
    refine h2.congr (Eventually.of_forall fun d => ?_)
    simp only [Function.comp_apply, hν, hD]
    congr 1
    ring
  refine (isBigO_one_of_continuous
    ((F.continuous_inv_Gamma_topS n j).continuousAt.mul hc)).congr' ?_ EventuallyEq.rfl
  have hpos : ∀ᶠ d in irr4, ∀ u ∈ F.U, 0 < (slack u (fun i => (n i : ℂ)) (d + 2 * j)).re := by
    refine (eventually_all_finite F.U.finite_toSet).2 fun u hu => ?_
    have hs : Continuous fun d : ℂ => (slack u (fun i => (n i : ℂ)) (d + 2 * j)).re := by
      unfold slack; fun_prop
    refine nhdsWithin_le_nhds (hs.continuousAt.eventually_const_lt ?_)
    have := h u hu
    beta_reduce
    rw [slack_eq]
    simp only [sub_self, zero_div, mul_zero, add_zero, intCast_re]
    exact_mod_cast this
  filter_upwards [hpos, eventually_irr] with d hd hi
  rw [normJ, F.Jline_zero_eq_lpIntegral hn (irr_add j hi) (F.lpConvergent_of_slack hd)]
  rfl

theorem topS_raise (n : Fin N → ℤ) (j : ℕ) (d : ℂ) (a : List ℕ)
    (ha : ∑ i : Fin N, a.getD i 0 ≤ F.Lp) :
    F.topS (raise n a) (j + 1) d =
      F.topS n j d + (F.Lp - ∑ i : Fin N, a.getD i 0 : ℕ) := by
  simp only [topS, raise]
  push_cast [Nat.cast_sub ha, Finset.sum_add_distrib]
  ring

/-- **The facet relations of the normalized integrals**, without a slack for the total degree. -/
theorem normJ_relation {u : List ℤ} (hu : u ∈ F.U) {n : Fin N → ℤ}
    (hn : ∀ i, 1 ≤ n i) (j : ℕ) :
    ∃ T : List (List ℕ × (ℂ → ℂ)),
      (∀ t ∈ T, t.1 ∈ F.G.map Prod.fst ∧ t.2 =O[irr4] fun _ => (1 : ℂ)) ∧
      ∀ᶠ d in irr4, (if isDeg N F.Lp u then 1 else
          (slack4 N u n j : ℂ) + (u.getD N 0 : ℤ) * ((d - 4) / 2)) * F.normJ n j d =
        (T.map fun t => (rowNat N u t.1 : ℂ) * t.2 d * F.normJ (raise n t.1) (j + 1) d).sum := by
  let r (t : List ℕ × ℕ) : ℕ := F.Lp - ∑ i : Fin N, t.1.getD i 0
  let o : ℕ := if isDeg N F.Lp u then 1 else 0
  let Q (t : List ℕ × ℕ) (d : ℂ) : ℂ := ∏ i ∈ Finset.range (r t - o), (F.topS n j d + (i + o : ℕ))
  have hQ (t : List ℕ × ℕ) : Continuous (Q t) := by
    simp only [Q, topS]; fun_prop
  refine ⟨F.G.map fun t => (t.1, fun d => (d + 2 * j) / 2 * t.2 * Q t d), ?_, ?_⟩
  · intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    refine ⟨List.mem_map_of_mem ht', isBigO_one_of_continuous (Continuous.continuousAt ?_)⟩
    have := hQ t'
    fun_prop
  filter_upwards [eventually_irr] with d hi
  have hd := irr_add j hi
  have hrel := F.slack_mul_Jline_zero u hn hd
  have hterm : ∀ t ∈ F.G, F.normJ (raise n t.1) (j + 1) d =
      (Gamma (F.topS n j d + (r t : ℕ)))⁻¹ *
        F.Jline (fun i => n i + (t.1.getD i 0 : ℤ)) (d + 2 * j + 2) 0 := fun t ht => by
    rw [normJ, F.topS_raise n j d t.1 (F.deg t ht)]
    congr 2
    push_cast
    ring
  rw [List.map_map]
  by_cases hD : isDeg N F.Lp u = true
  · have hD' := hD
    simp only [isDeg, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
      true_implies] at hD'
    have hs : slack u (fun i => (n i : ℂ)) (d + 2 * j) = F.topS n j d := by
      simp only [slack, topS, hD'.1, hD'.2]
      push_cast
      simp only [neg_mul, one_mul, Finset.sum_neg_distrib]
      ring
    have h0 : F.topS n j d ≠ 0 := by
      have := F.nonRes_of_pos hn hd u hu 0
      rwa [hs, Nat.cast_zero, neg_zero] at this
    rw [hs] at hrel
    rw [ite_eq_left hD, one_mul]
    refine mul_left_cancel₀ h0 ?_
    rw [normJ, mul_left_comm, hrel, ← mul_assoc, ← List.sum_map_mul_left,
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
      have hg := inv_Gamma_shift (F.topS n j d) (r t)
      rw [hm, Finset.prod_range_succ'] at hg
      have hQt : Q t d = ∏ i ∈ Finset.range m, (F.topS n j d + ((i + 1 : ℕ) : ℂ)) := by
        simp only [Q, o, hD, ite_true, hm, Nat.add_sub_cancel]
      rw [hg, hQt, hm]
      push_cast
      ring
  · rw [ite_eq_right hD, ← slack_eq, normJ, mul_left_comm, hrel, ← mul_assoc,
      ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp_apply]
    rw [hterm t ht, inv_Gamma_shift (F.topS n j d) (r t)]
    have hQt : Q t d = ∏ i ∈ Finset.range (r t), (F.topS n j d + (i : ℂ)) := by
      simp [Q, o, hD]
    rw [hQt]
    push_cast
    ring

/-- **The bound for the poles of the continued integrals**: if the table `P` passes the check, the
integral at a positive label whose state has the entry `p` is `O((d - 4) ^ (-p))`. -/
theorem isBigO_normJ {P : List ℤ → Option (ℕ × ℕ)}
    (hP : ∀ v p k, P v = some (p, k) →
      stepOk N F.U (isDeg N F.Lp) (F.G.map Prod.fst) P v p k = true)
    {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {j p k : ℕ} (h : P (state F.U n j) = some (p, k)) :
    F.normJ n j =O[irr4] fun d => ((d - 4)⁻¹) ^ p := by
  refine isBigO_of_table irr4_id ?_ ?_ (fun n j hn => F.isBigO_normJ_base hn)
    (fun u hu n j hn => F.normJ_relation hu hn j) hP hn h
  · filter_upwards [eventually_irr] with d hd h4
    exact hd 4 (by simpa using h4)
  · intro u hu a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    exact F.valid u hu t ht

end QED.DimReg.LineCont.FacetFamily
