/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.ThreeLoopLineRel
public import QED.DimReg.F3cJetPoly
import QED.DimReg.ThreeLoopPolyEval

/-!
# Values of a line family: explicit formulas and a weighted scaleless criterion

* `LineFamily.val_of_pos`: at positive labels the value is the normalized continued integral.
* `LineFamily.val_eq_raised`: at any label, the value as a combination of values in dimension
  `d + 2` with a larger power of the line `i` (for `nᵢ ≤ 0`: the rule that lowers `nᵢ`).
* `LineFamily.val_eq_zero_of_weight`: `val_eq_zero_of_sector` with weights on several lines: a
  sector is scaleless if the polynomial is homogeneous of degree `m ≠ 0` for weights `μ`, up to
  terms that contain a line of the sector.
* `F3cJet.val_eq_zero_of_jetWeight`: the same from a check on the list of terms.
-/

@[expose] public section

open Complex Filter Topology Set QED.DimReg QED.DimReg.Sector QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (atRe Irr)

namespace QED.DimReg.LineCont

variable {N : ℕ}

namespace LineFamily

/-- At positive labels the value is the normalized continued integral. -/
theorem val_of_pos (F : LineFamily N) {n : Fin N → ℤ} (hn : ∀ i, 1 ≤ n i) {d : ℂ} (hd : Irr d) :
    F.val n d = F.normF n d 0 * F.Jline n d 0 :=
  tendsto_nhds_unique (F.tendsto_Iline n hd)
    ((F.continuousAt_Iline_pos hn hd).tendsto.mono_left nhdsWithin_le_nhds)

/-- **The value by raising the line `i`.** All labels on the right have a larger power of `i`. -/
theorem val_eq_raised (F : LineFamily N) (i : Fin N) (n : Fin N → ℤ) {d : ℂ} (hd : Irr d) :
    F.val n d = ((F.R i).map fun t =>
      (t.1 : ℂ) * F.rho' i n d t.2 0 * F.val (n + natZ t.2) (d + 2)).sum := by
  have hr := F.nhdsNE_normalized (P := fun l => lineNu F.w n l i)
    (differentiable_lineNu _ _ _) (F.R i)
    (F.eventually_normalized (F.R i) (fun t ht => (F.raise_spec i t ht).2)
      (F.eventually_raise i n d))
  have he : F.Iline n d =ᶠ[𝓝[≠] (0 : ℂ)] fun l => ((F.R i).map fun t =>
      (t.1 : ℂ) * F.rho' i n d t.2 l * F.Iline (n + natZ t.2) (d + 2) l).sum := by
    filter_upwards [hr, F.eventually_lineNu_ne n i] with l hl hn
    apply mul_left_cancel₀ hn
    rw [hl, ← list_sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [F.rho_eq_mul i n d (F.raise_spec i t ht).1]
    ring
  exact tendsto_nhds_unique ((F.tendsto_Iline n hd).congr' he)
    (TwoLoopSESector.tendsto_list_sum (F.R i) (f := fun t l =>
      (t.1 : ℂ) * F.rho' i n d t.2 l * F.Iline (n + natZ t.2) (d + 2) l) fun t _ =>
        (tendsto_const_nhds.mul ((F.analyticAt_rho' i n d t.2 0).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)).mul (F.tendsto_Iline _ hd.add_two))

private theorem polyEval_weight (c : ℤ) (b : Fin N) (x : Fin N → ℝ) :
    polyEval [(c, (Pi.single b 1 : Fin N → ℕ))] x = c * x b := by
  have h := polyEval_single' b x
  simp only [polyEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_one, one_mul, add_zero] at h ⊢
  rw [h]

/-- The scaling relation for weights `μ`, from `Σ μ_b x_b ∂_b G = m G + r`. -/
theorem eventually_scaling_weight (F : LineFamily N) (μ : Fin N → ℤ) (m : ℤ) (r : MonoList N)
    (hr : ∀ x, ∑ b, (μ b : ℝ) * (x b * F.G' b x) = m * F.S.G.eval x + polyEval r x)
    (n : Fin N → ℤ) (d₀ : ℂ) :
    ∀ᶠ l in atRe, (∑ b, (μ b : ℂ) * lineNu F.w n l b - m * (lineD F.h d₀ l / 2)) *
      F.Jline n d₀ l - lineD F.h d₀ l / 2 *
        (r.map fun t => (t.1 : ℂ) * F.Jline (n + natZ t.2) (d₀ + 2) l).sum = 0 := by
  have h := F.eventually_annihilator (fun b => [(μ b, Pi.single b 1)])
    [(m, (0 : Fin N → ℕ))] r (fun b => (F.R b).map fun t => (μ b * t.1, t.2))
    (fun x => by
      simp only [polyEval_weight, mul_assoc, hr]
      simp [polyEval, monoEval])
    (fun b x => by
      rw [polyEval_weight, mul_assoc, F.raise]
      simp only [polyEval, List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      simp [mul_assoc]) n d₀
  filter_upwards [h] with l hl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowZ_single, natZ_zero,
    add_zero, Pi.single_eq_same, Nat.cast_one, add_sub_cancel_right] at hl
  rw [← Finset.sum_mul] at hl
  linear_combination hl

/-- **A sector that is scaleless for weights vanishes**: if `Σ μ_b x_b ∂_b G = m G + r` with
`m ≠ 0` and every monomial of `r` divisible by some `x_a`, `a ∈ S`, then `val n d₀ = 0` whenever
`n_a ≤ 0` for all `a ∈ S` and `d₀` is irrational. -/
theorem val_eq_zero_of_weight (F : LineFamily N) (S : Finset (Fin N)) (μ : Fin N → ℤ) (m : ℤ)
    (hm : m ≠ 0) (r : MonoList N)
    (hr : ∀ x, ∑ b, (μ b : ℝ) * (x b * F.G' b x) = m * F.S.G.eval x + polyEval r x)
    (hspec : ∀ t ∈ r, ∑ j, t.2 j ≤ F.Lp ∧ ∃ a ∈ S, 1 ≤ t.2 a) (n : Fin N → ℤ)
    (hn : ∀ a ∈ S, n a ≤ 0) {d₀ : ℂ} (hd : Irr d₀) : F.val n d₀ = 0 := by
  suffices h : ∀ k, ∀ n : Fin N → ℤ, depth S n ≤ k → (∀ a ∈ S, n a ≤ 0) → ∀ d₀, Irr d₀ →
      F.val n d₀ = 0 from h _ n le_rfl hn d₀ hd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n hk hn d₀ hd
  have hrel := F.val_relation hd
    (P := fun l => ∑ b, (μ b : ℂ) * lineNu F.w n l b - m * (lineD F.h d₀ l / 2))
    (by unfold lineNu lineD; fun_prop) r (fun t ht => (hspec t ht).1)
    (F.eventually_scaling_weight μ m r hr n d₀)
  rw [List.sum_eq_zero fun x hx => ?_] at hrel
  · refine (mul_eq_zero.1 hrel).resolve_left fun h => hd (2 * (∑ b, μ b * n b : ℤ) / m) ?_
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    simp only [lineNu, lineD, add_zero, mul_zero] at h
    push_cast
    rw [eq_div_iff hm']
    linear_combination -2 * h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, haS, hta⟩ := (hspec t ht).2
    by_cases hin : ∀ b ∈ S, (n + natZ t.2) b ≤ 0
    · have hlt : depth S (n + natZ t.2) < depth S n := by
        refine Finset.sum_lt_sum (fun b hb => ?_) ⟨a, haS, ?_⟩
        · have := hin b hb
          simp only [Pi.add_apply, natZ] at this ⊢
          omega
        · have := hin a haS
          simp only [Pi.add_apply, natZ] at this ⊢
          omega
      rw [ih _ (by omega) _ le_rfl hin _ hd.add_two, mul_zero]
    · push Not at hin
      obtain ⟨b, hbS, hb⟩ := hin
      simp only [Pi.add_apply, natZ] at hb
      rw [F.rho_zero_eq_zero (hn b hbS) (by omega), mul_zero, zero_mul]

end LineFamily

end QED.DimReg.LineCont

namespace QED.DimReg.F3cJet

open QED.DimReg.LineCont

variable {N : ℕ}

/-- The weight of an exponent. -/
def jetWt (N : ℕ) (μ : List ℤ) (α : List ℕ) : ℤ := ∑ b : Fin N, μ.getD b 0 * (α.getD b 0 : ℤ)

/-- The check that `G` has weight `m` modulo the variables of `S`. -/
def jetWeight (N L : ℕ) (G : NPoly) (S : List ℕ) (μ : List ℤ) (m : ℤ) : Bool :=
  G.all fun t => (decide (jetWt N μ t.1 = m) || S.any fun a => decide (1 ≤ t.1.getD a 0)) &&
    decide (((List.range N).map fun k => t.1.getD k 0).sum ≤ L)

/-- **A sector checked to be scaleless for weights vanishes.** -/
theorem val_eq_zero_of_jetWeight (F : LineFamily N) (G : NPoly) (hG : F.S.G = G)
    (hG' : ∀ i x, F.G' i x = ZPoly.eval (ZPoly.diff i (ZPoly.ofN G)) x) (S : Finset (Fin N))
    (μ : List ℤ) (m : ℤ) (hm : m ≠ 0)
    (h : jetWeight N F.Lp G (S.toList.map Fin.val) μ m = true) (n : Fin N → ℤ) (d : ℂ)
    (hn : ∀ a ∈ S, n a ≤ 0) (hd : Irr d) : F.val n d = 0 := by
  let r : ZPoly := (G.filter fun t => !decide (jetWt N μ t.1 = m)).map fun t =>
    (t.1, (t.2 : ℤ) * (jetWt N μ t.1 - m))
  refine F.val_eq_zero_of_weight S (fun b => μ.getD b 0) m hm (ZPoly.toML r) (fun x => ?_)
    (fun t ht => ?_) n hn hd
  · simp only [hG', hG, ZPoly.polyEval_toML, jetRaise_eval, r]
    clear h r hG hG'
    induction G with
    | nil => simp [jetRaise, NPoly.eval, ZPoly.ofN]
    | cons t G ih =>
      have hw : ∑ b : Fin N, ((μ.getD b 0 : ℤ) : ℝ) * (t.1.getD b 0 : ℝ) = jetWt N μ t.1 := by
        simp [jetWt]
      have hs : ∑ b : Fin N, ((μ.getD b 0 : ℤ) : ℝ) *
          ZPoly.eval (jetRaise b (ZPoly.ofN (t :: G))) x = jetWt N μ t.1 * t.2 * mono t.1 x +
            ∑ b : Fin N, ((μ.getD b 0 : ℤ) : ℝ) * ZPoly.eval (jetRaise b (ZPoly.ofN G)) x := by
        rw [← hw, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rcases Nat.eq_zero_or_pos (t.1.getD b 0) with h0 | h0
        · simp only [jetRaise, ZPoly.ofN, List.map_cons, List.filter_cons, h0]
          simp
        · simp only [jetRaise, ZPoly.ofN, List.map_cons, List.filter_cons]
          rw [ite_eq_left (decide_eq_true (Nat.succ_le_of_lt h0)), List.map_cons, ZPoly.eval_cons]
          push_cast
          ring
      rw [hs, ih]
      simp only [NPoly.eval, List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h1 : jetWt N μ t.1 = m
      · rw [ite_eq_right (by simp [h1]), h1]
        ring
      · rw [ite_eq_left (by simp [h1]), List.map_cons, ZPoly.eval_cons]
        push_cast
        ring
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    rw [List.mem_filter] at hv
    have h1 := List.all_eq_true.1 h v hv.1
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_map,
      Finset.mem_toList, decide_eq_true_eq] at h1
    refine ⟨le_trans (le_of_eq (sum_map_range fun k => v.1.getD k 0).symm) h1.2, ?_⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, h2⟩ := h1.1.resolve_left (by simpa using hv.2)
    exact ⟨a, ha, h2⟩

end QED.DimReg.F3cJet
