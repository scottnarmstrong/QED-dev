/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LinkDominate
public import QED.FourLoop.LoopB.LinkReal
public import QED.FourLoop.LoopB.PathMajorant

/-!
# Group IV(b): convergence of each product

* `path_integrable`: on the path each product converges with the real parts of the lines;
* `exists_majorant`: **each product has a majorant for real momenta**, uniform for `d → 4` and near
  the loop mass `M`;
* `tendsto_wordFrac`: a product is continuous at `d = 4`, at `M` and where the additional component
  is zero;
* `integrable_four`: the products are integrable at `d = 4`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.DimReg QED.DimReg.FormalTrace
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.LoopB.Link

variable {E : Fin 3} {w : Fin 27} {n : Fin 15 → ℕ} {s : List (Factor Mom)} {M : ℝ}

/-- On the path each product converges with the real parts of the lines. -/
theorem path_integrable (hM : 1 / 2 < M) (h : IsTerm E w n s) :
    ∀ᶠ z : ℝ × ℝ in toFour ×ˢ 𝓝 M, Integrable (fun x =>
      ‖numer E w (z.1 : ℂ) (z.2 : ℂ) (gramAt pathShift 2 x) s‖ /
        ∏ h, ((formX E z.2).lineAt (gramAt pathShift 2 x) h).re ^ n h) (dimMeasure z.1 2) :=
  path_integrable_of hM h fun hR hm hF => majorant_of_lineBounds elecWeight_path h hR hm hF

/-- Only the lines have a power, for complex factors. -/
theorem prod_lines_complex (h : IsTerm E w n s) (f : Fin 15 → ℂ) :
    ∏ h, f h ^ n h = ∏ i, f (linesX i) ^ n (linesX i) := by
  refine (Fin.prod_univ_add (M := ℂ) (a := 12) (b := 3) _).trans ?_
  have h1 (i : Fin 3) : f (Fin.natAdd 12 i) ^ n (Fin.natAdd 12 i) = 1 := by
    rw [powers_off h, pow_zero]
    rintro ⟨j, hj⟩
    have h2 : j.val = 12 + i.val := congrArg Fin.val hj
    omega
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const_one, mul_one]
  rfl

/-- **Each product has a majorant for real momenta**, uniform for `d → 4` and near `M`. -/
theorem exists_majorant (hM : 1 / 2 < M) (h : IsTerm E w n s) : ∃ G δ,
    Majorant (toFour ×ˢ 𝓝 M) (fun z x => wordFrac E w z.1 z.2 n (gramAt 0 2 x) s) G δ := by
  refine majorant_of_lineBounds elecWeight_real h (real_lineBounds hM E) ?_ ?_
  · refine .of_forall fun z => Measurable.aestronglyMeasurable ?_
    have hσ : Measurable (0 : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) := measurable_zero
    exact (measurable_numer E w z.1 z.2 s hσ).div (Finset.measurable_fun_prod _ fun h _ =>
      (measurable_lineAt (formX E z.2) 2 hσ h).pow_const _)
  · refine .of_forall fun z => ae_of_all _ fun x => le_of_eq ?_
    rw [wordFrac, prod_lines_complex h, norm_div, norm_prod]
    simp only [norm_pow]

/-! ### Continuity -/

/-- The numerators are continuous in the dimension, the mass and the scalar products. -/
theorem continuous_numer (E : Fin 3) (w : Fin 27) (s : List (Factor Mom)) :
    Continuous fun p : ℂ × ℂ × (Fin 5 → Fin 5 → ℂ) => numer E w p.1 p.2.1 p.2.2 s := by
  let d : C(ℂ × ℂ × (Fin 5 → Fin 5 → ℂ), ℂ) := ⟨fun p => p.1, by fun_prop⟩
  let m : C(ℂ × ℂ × (Fin 5 → Fin 5 → ℂ), ℂ) := ⟨fun p => p.2.1, by fun_prop⟩
  let G : Fin 5 → Fin 5 → C(ℂ × ℂ × (Fin 5 → Fin 5 → ℂ), ℂ) := fun a b =>
    ⟨fun p => p.2.2 a b, by fun_prop⟩
  have h (p : ℂ × ℂ × (Fin 5 → Fin 5 → ℂ)) : numer E w d m G s p = numer E w p.1 p.2.1 p.2.2 s :=
    map_numer ((Pi.evalRingHom (fun _ : ℂ × ℂ × (Fin 5 → Fin 5 → ℂ) => ℂ) p).comp
      ContinuousMap.coeFnRingHom) E w d m G s
  exact (numer E w d m G s).continuous.congr h

theorem continuous_line (E : Fin 3) (k : Fin 4 → Fin 4 → ℝ) (h : Fin 15) :
    Continuous fun p : ℝ × ℝ => (formX E p.1).lineAt (gramAt 0 2 (k, p.2)) h := by
  refine continuous_lineAt 0 2 k h (fun _ => rfl) ?_
  have e (m : ℝ) : (formX E m).m h = ((secX E).var h).a + ((secX E).var h).b * m ^ 2 := rfl
  simp only [e]
  fun_prop

/-- **Continuity of a product** at `d = 4`, at `M` and at `t = 0`. -/
theorem tendsto_wordFrac (hM : 1 / 2 < M) (h : IsTerm E w n s) :
    ∀ᵐ k : Fin 4 → Fin 4 → ℝ, Tendsto (fun z : (ℝ × ℝ) × ℝ =>
      wordFrac E w z.1.1 z.1.2 n (gramAt 0 2 (k, z.2)) s) ((toFour ×ˢ 𝓝 M) ×ˢ 𝓝[>] 0)
        (𝓝 (wordFrac E w 4 M n (gramAt 0 2 (k, 0)) s)) := by
  filter_upwards [ae_all_iff.2 (ae_lineMom_ne_zero E)] with k hk
  have hl : (toFour ×ˢ 𝓝 M) ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 ((4, M), 0) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact Filter.prod_mono (Filter.prod_mono nhdsWithin_le_nhds le_rfl) nhdsWithin_le_nhds
  have h1 : Continuous fun z : (ℝ × ℝ) × ℝ =>
      numer E w (z.1.1 : ℂ) (z.1.2 : ℂ) (gramAt 0 2 (k, z.2)) s := by
    refine (continuous_numer E w s).comp (f := fun z : (ℝ × ℝ) × ℝ =>
      ((z.1.1 : ℂ), (z.1.2 : ℂ), gramAt 0 2 (k, z.2))) ?_
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
    exact continuous_pi fun a => continuous_pi fun b =>
      (continuous_gramAt 0 2 k a b).comp continuous_snd
  have h2 : Continuous fun z : (ℝ × ℝ) × ℝ =>
      ∏ h, (formX E z.1.2).lineAt (gramAt 0 2 (k, z.2)) h ^ n h :=
    continuous_finsetProd _ fun h _ => ((continuous_line E k h).comp
      (f := fun z : (ℝ × ℝ) × ℝ => (z.1.2, z.2)) (by fun_prop)).pow _
  have h3 : ∏ h, (formX E M).lineAt (gramAt 0 2 (k, 0)) h ^ n h ≠ 0 := by
    rw [prod_lines_complex h]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _
      (norm_pos_iff.1 ((lineBounds_real hM E (k, 0) hk).pos i))
  have h4 := (h1.tendsto ((4, M), 0)).div (h2.tendsto ((4, M), 0)) h3
  refine (h4.mono_left hl).congr fun z => rfl

/-- **The products are integrable at `d = 4`.** -/
theorem integrable_four (hM : 1 / 2 < M) (h : IsTerm E w n s) :
    Integrable fun k : Fin 4 → Fin 4 → ℝ => wordFrac E w 4 M n (gramAt 0 2 (k, 0)) s := by
  obtain ⟨G, hG0, hG, hb⟩ := bound_of_lineBounds elecWeight_real 4 M h
  have hσ : Measurable (0 : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ) := measurable_zero
  have hm : Measurable fun x => wordFrac E w 4 M n (gramAt 0 2 x) s :=
    (measurable_numer E w 4 M s hσ).div (Finset.measurable_fun_prod _ fun h _ =>
      (measurable_lineAt (formX E M) 2 hσ h).pow_const _)
  refine hG.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 (ae_lineMom_ne_zero E)] with k hk
  have h1 := hb 4 M (by norm_num) (by linarith) 0 _ (k, 0) (lineBounds_real hM E (k, 0) hk)
    le_rfl hk
  have h2 : 1 ≤ ∏ i, (1 + ‖k i‖) ^ tiny := Finset.prod_induction _ (1 ≤ ·)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ =>
      Real.one_le_rpow (by linarith [norm_nonneg (k i)]) (by norm_num [tiny])
  have h3 : ‖wordFrac E w 4 M n (gramAt 0 2 (k, 0)) s‖ ≤ G k := by
    refine le_trans (le_of_eq ?_) (h1.trans_eq ?_)
    · rw [wordFrac, prod_lines_complex h, norm_div, norm_prod]
      simp only [norm_pow]
    · simp
  exact h3.trans (le_mul_of_one_le_right (hG0 k) h2)

end QED.FourLoop.LoopB.Link

end
