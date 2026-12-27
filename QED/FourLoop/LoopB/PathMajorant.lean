/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DimGauss
public import QED.FourLoop.LoopB.LinkFacts
public import QED.FourLoop.LoopB.LinkModel
public import QED.FourLoop.LoopB.LinkNumer
public import QED.FourLoop.LoopB.PathElectron
public import QED.FourLoop.LoopB.PathPos

/-!
# Group IV(b): the products on the path

* `path_lineBounds`: **the bounds of the single lines on the path**, with one number `C` for all
  loop masses near `M`;
* `pathQuot`: the size of a product on the path; `measurable_pathQuot`: it is measurable;
  `norm_pathQuot`: its numerator and its lines;
* `integrable_of_majorant`: a product with a majorant is integrable for `d` near `4`;
* `path_integrable_of`: **the products converge on the path**, if the bounds of the lines give a
  majorant.
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace
open QED.FourLoop.SetThree.Num (toFour)

namespace QED.FourLoop.LoopB.Link

variable {E : Fin 3} {w : Fin 27} {n : Fin 15 → ℕ} {s : List (Factor Mom)} {M : ℝ}

theorem lineMom_outer (E : Fin 3) (k : Fin 4 → Fin 4 → ℝ) :
    lineMom E 0 k = k 0 ∧ lineMom E 2 k = k 1 := by
  constructor <;> fin_cases E <;>
    simp [lineMom, lineCoef, secX, outerVars, Sec.var, Fin.sum_univ_four]

/-- The bounds of the lines at one point, for a loop mass above `a > 1 / 2`. -/
theorem lineBounds_path {a m C : ℝ} (ha : 1 / 2 < a) (hm : a ≤ m) (hC : 2 ≤ C)
    (hC' : 1 ≤ C * (a ^ 2 - 1 / 4)) (x : Point) (hx : ∀ h, lineMom E h x.1 ≠ 0) :
    LineBounds C E pathShift pathElec
      (fun h x => ((formX E m).lineAt (gramAt pathShift 2 x) (linesX h)).re) x := by
  have h0 (h : Fin 12) : 0 ≤ lineSq E h x :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hpos (h : Fin 12) := re_pos (E := E) (ha.trans_le hm) h x (hx h)
  have hel (i : Fin 2) (hi : x.1 (i.castLE (by norm_num)) ≠ 0) :
      (((formX E m).lineAt (gramAt pathShift 2 x) (linesX (![4, 5] i))).re)⁻¹ ≤
        C * pathElec (x.1 (i.castLE (by norm_num))) :=
    (inv_re_electron_le i x hi).trans
      (le_mul_of_one_le_left (pathElec_nonneg _) (by linarith))
  obtain ⟨e0, e1⟩ := lineMom_outer E x.1
  refine ⟨fun h hh => ?_, ⟨?_, ?_⟩, fun h hh => ?_, hpos, fun h hh => ?_, fun h hh => ?_⟩
  · have h1 := le_re_photon (E := E) (M := m) h hh x
    have h2 := hpos h
    have h3 : lineSq E h x ≤
        2 * ((formX E m).lineAt (gramAt pathShift 2 x) (linesX h)).re := by
      unfold lineSq
      nlinarith [sq_nonneg (lineCoef E h 2 * x.2)]
    exact h3.trans (mul_le_mul_of_nonneg_right hC h2.le)
  · rw [e0]
    exact hel 0 (e0 ▸ hx 0)
  · rw [e1]
    exact hel 1 (e1 ▸ hx 2)
  · have h1 := le_re_loop (E := E) (M := m) h hh x
    have h2 : a ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by linarith) hm 2
    have h3 := h0 h
    have h4 : lineSq E h x + (a ^ 2 - 1 / 4) ≤
        ((formX E m).lineAt (gramAt pathShift 2 x) (linesX h)).re := by
      unfold lineSq
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by linarith))
    nlinarith
  · have h1 := shift_photon_le (E := E) h hh x.1
    have h2 := h0 h
    have h3 : (∑ b : Fin 3, lineMom E h x.1 b.succ ^ 2) ≤ lineSq E h x := by
      unfold lineSq
      rw [Fin.sum_univ_succ (n := 3)]
      linarith [sq_nonneg (lineMom E h x.1 0), sq_nonneg (lineCoef E h 2 * x.2)]
    rw [sum_norm_lineVal]
    change lineSq E h x + _ ≤ _
    nlinarith
  · have h1 := norm_loop_le (E := E) h hh x
    have h2 := h0 h
    change _ ≤ lineSq E h x + 1 / 4 at h1
    nlinarith

/-- **The bounds of the lines on the path**, almost everywhere and near a loop mass
`M > 1 / 2`. -/
theorem path_lineBounds (hM : 1 / 2 < M) (E : Fin 3) : ∃ C, ∀ᶠ m in 𝓝 M, ∀ᵐ x ∂halfSpace,
    LineBounds C E pathShift pathElec
      (fun h x => ((formX E m).lineAt (gramAt pathShift 2 x) (linesX h)).re) x := by
  obtain ⟨a, ha, haM⟩ := exists_between hM
  have h1 : 0 < a ^ 2 - 1 / 4 := by nlinarith
  refine ⟨max 2 (a ^ 2 - 1 / 4)⁻¹, ?_⟩
  filter_upwards [eventually_ge_nhds haM] with m hm
  filter_upwards [ae_halfSpace (ae_all_iff.2 (ae_lineMom_ne_zero E))] with x hx
  refine lineBounds_path ha hm (le_max_left _ _) ?_ x hx.1
  calc (1 : ℝ) = (a ^ 2 - 1 / 4)⁻¹ * (a ^ 2 - 1 / 4) := (inv_mul_cancel₀ h1.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h1.le

/-! ### The products -/

/-- The size of a product on the path: the numerator over the real parts of the lines. -/
noncomputable def pathQuot (E : Fin 3) (w : Fin 27) (n : Fin 15 → ℕ) (s : List (Factor Mom))
    (z : ℝ × ℝ) (x : Point) : ℝ :=
  ‖numer E w (z.1 : ℂ) (z.2 : ℂ) (gramAt pathShift 2 x) s‖ /
    ∏ h, ((formX E z.2).lineAt (gramAt pathShift 2 x) h).re ^ n h

/-- The numerators are measurable, for any measurable shift. -/
theorem measurable_numer (E : Fin 3) (w : Fin 27) (d M : ℝ) (s : List (Factor Mom))
    {σ : (Fin 4 → Fin 3 → ℝ) → Fin 4 → ℝ} (hσ : Measurable σ) :
    Measurable fun x => numer E w (d : ℂ) (M : ℂ) (gramAt σ 2 x) s := by
  simp only [← aeval_numer E w d M (gramAt_symm σ 2 _) (gramAt_ext σ 2 _) s]
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  exact Finset.measurable_fun_sum _ fun m _ => (Finset.measurable_fun_prod _ fun h _ =>
    (measurable_lineAt (formX E M) 2 hσ h).pow_const _).const_mul _

theorem measurable_pathQuot (E : Fin 3) (w : Fin 27) (n : Fin 15 → ℕ) (s : List (Factor Mom))
    (z : ℝ × ℝ) : Measurable (pathQuot E w n s z) := by
  have hσ : Measurable pathShift := measurable_pathShiftOn _
  exact (measurable_numer E w z.1 z.2 s hσ).norm.div (Finset.measurable_fun_prod _ fun h _ =>
    (Complex.measurable_re.comp (measurable_lineAt (formX E z.2) 2 hσ h)).pow_const _)

/-- Only the lines have a power. -/
theorem prod_lines (h : IsTerm E w n s) (f : Fin 15 → ℝ) :
    ∏ h, f h ^ n h = ∏ i, f (linesX i) ^ n (linesX i) := by
  refine (Fin.prod_univ_add (M := ℝ) (a := 12) (b := 3) _).trans ?_
  have h1 (i : Fin 3) : f (Fin.natAdd 12 i) ^ n (Fin.natAdd 12 i) = 1 := by
    rw [powers_off h, pow_zero]
    rintro ⟨j, hj⟩
    have h2 : j.val = 12 + i.val := congrArg Fin.val hj
    omega
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const_one, mul_one]
  rfl

theorem norm_pathQuot (hM : 1 / 2 < M) (h : IsTerm E w n s) (d : ℝ) :
    ∀ᵐ x ∂halfSpace, ‖(pathQuot E w n s (d, M) x : ℂ)‖ ≤
      ‖numer E w (d : ℂ) (M : ℂ) (gramAt pathShift 2 x) s‖ /
        ∏ i, ((formX E M).lineAt (gramAt pathShift 2 x) (linesX i)).re ^ n (linesX i) := by
  filter_upwards [ae_halfSpace (ae_all_iff.2 (ae_lineMom_ne_zero E))] with x hx
  have h1 : 0 < ∏ i, ((formX E M).lineAt (gramAt pathShift 2 x) (linesX i)).re ^ n (linesX i) :=
    Finset.prod_pos fun i _ => pow_pos (re_pos hM i x (hx.1 i)) _
  rw [Complex.norm_real, pathQuot, prod_lines h, Real.norm_of_nonneg
    (div_nonneg (norm_nonneg _) h1.le)]

/-- A product with a majorant is integrable on the path. -/
theorem integrable_of_majorant {G : (Fin 4 → Fin 4 → ℝ) → ℝ} {δ : ℝ}
    (h : Majorant (toFour ×ˢ 𝓝 M) (fun z x => (pathQuot E w n s z x : ℂ)) G δ) :
    ∀ᶠ z : ℝ × ℝ in toFour ×ˢ 𝓝 M, Integrable (pathQuot E w n s z) (dimMeasure z.1 2) := by
  filter_upwards [h.integrable tendsto_fst 2] with z hz
  exact hz.re

/-- **On the path each product converges with the real parts of the lines**, if the bounds of the
single lines give a majorant. The hypothesis `H` is that statement for the path. -/
theorem path_integrable_of (hM : 1 / 2 < M) (h : IsTerm E w n s)
    (H : ∀ {C : ℝ} {F : ℝ × ℝ → Point → ℂ},
      (∀ᶠ m in 𝓝 M, ∀ᵐ x ∂halfSpace, LineBounds C E pathShift pathElec
        (fun h x => ((formX E m).lineAt (gramAt pathShift 2 x) (linesX h)).re) x) →
      (∀ᶠ z in toFour ×ˢ 𝓝 M, AEStronglyMeasurable (F z) halfSpace) →
      (∀ᶠ z : ℝ × ℝ in toFour ×ˢ 𝓝 M, ∀ᵐ x ∂halfSpace, ‖F z x‖ ≤
        ‖numer E w (z.1 : ℂ) (z.2 : ℂ) (gramAt pathShift 2 x) s‖ /
          ∏ i, ((formX E z.2).lineAt (gramAt pathShift 2 x) (linesX i)).re ^ n (linesX i)) →
      ∃ G δ, Majorant (toFour ×ˢ 𝓝 M) F G δ) :
    ∀ᶠ z : ℝ × ℝ in toFour ×ˢ 𝓝 M, Integrable (fun x =>
      ‖numer E w (z.1 : ℂ) (z.2 : ℂ) (gramAt pathShift 2 x) s‖ /
        ∏ h, ((formX E z.2).lineAt (gramAt pathShift 2 x) h).re ^ n h) (dimMeasure z.1 2) := by
  obtain ⟨C, hC⟩ := path_lineBounds hM E
  obtain ⟨G, δ, hG⟩ := H (F := fun z x => (pathQuot E w n s z x : ℂ)) hC
    (.of_forall fun z =>
      (Complex.measurable_ofReal.comp (measurable_pathQuot E w n s z)).aestronglyMeasurable)
    ((tendsto_snd.eventually (eventually_gt_nhds hM)).mono fun z hz => norm_pathQuot hz h z.1)
  exact integrable_of_majorant hG

end QED.FourLoop.LoopB.Link

end
