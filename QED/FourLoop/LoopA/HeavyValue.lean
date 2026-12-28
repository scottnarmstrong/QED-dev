/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.HeavyTable
public import QED.FourLoop.LoopC.LinkTerms
import QED.FourLoop.LoopC.LinkLimit
import QED.FourLoop.LoopC.MeanMajorant
import QED.FourLoop.LoopC.MeanShift
import QED.FourLoop.LoopC.PathConv

/-!
# Group IV(a): the values of the products at `d = 4`

On the path of integration the square `s` of each photon momentum has a real part that is not
negative. Hence the factor `s / (s + T)` of a massive photon is at most `1` in size, and the bounds
of group IV(c) hold for the products with a massive photon. No subtraction is needed.

* `norm_heavyFac_le`: the bound of the factor;
* `valA_eq_integral`: the value of a product is an integral on the path, with the mean over the
  reflection of the loop momentum;
* `tendsto_valA`: **the value of a product tends to a convergent integral** over four momenta.
-/

@[expose] public section

open Matrix MeasureTheory Filter Topology Set
open QED.DimReg QED.DimReg.GaussCert QED.DimReg.FormalTrace QED.DimReg.LineCone
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.SetThree.Num (Dims toFour toFour_dims irr_of_dims)
open QED.FourLoop.LoopB.Link (lines ae_halfSpace)
open QED.FourLoop.LoopC

namespace QED.FourLoop.LoopA

variable {F : Fin 2} {T d : ℝ} {i : Fin 8}

/-! ### The form -/

/-- The vector of a line. -/
noncomputable def vecA (F : Fin 2) (i : Fin 11) : Fin 5 → ℝ := ((famA F).var i).vec 4

/-- **The lines of the two families**: they are on the mass shell, and each label has a value. -/
theorem formA_facts (F : Fin 2) (hT : 0 < T) (hd : Irr d) :
    (OnShell (vecA F) fun i => (formA F T).m (lines i)) ∧
      (∀ i, (formA F T).B (lines i) = vecMulVec (vecA F i) (vecA F i)) ∧
        (∀ h, ((formA F T).B h).IsSymm) ∧ (formA F T).Valued lines d (-1) := by
  have hv := (Families.valued hd hT F).2
  rw [(Families.shell F).sq] at hv
  have hs := (Families.shell F).shell
  refine ⟨?_, ?_, (famA F).form_symm 4 T, ?_⟩
  · fin_cases F <;> exact hs.onShell hT.le
  · fin_cases F <;> exact fun i => hs.form_eq i
  · fin_cases F <;> exact hv

theorem base_formA (F : Fin 2) (i : Fin 8) : ∃ b : Fin 4 → Fin 11, IsBase (loopPart (vecA F)) b ∧
    ∀ a, 0 < lineP i (lines (b a)) := by
  refine ⟨![0, 2, 5, 8], ?_, ?_⟩
  · have e1 : ∀ (F : Fin 2) (a b : Fin 4),
        ((famA F).var (![0, 2, 5, 8] a : Fin 11)).u.getD b 0 = if a = b then 1 else 0 := by decide
    have e2 : (of fun k => loopPart (vecA F) (![0, 2, 5, 8] k)) = 1 := by
      ext a b
      change ((((famA F).var (![0, 2, 5, 8] a : Fin 11)).u.getD b 0 : ℤ) : ℝ) = _
      rw [e1, one_apply]
      split_ifs <;> simp
    rw [IsBase, e2, det_one]
    exact one_ne_zero
  · revert i; decide

theorem lineP_off (i : Fin 8) : ∀ h ∉ range lines, lineP i h = 0 := by
  intro h hh
  have h1 : 11 ≤ h.val := by
    by_contra h2
    exact hh ⟨⟨h.val, by omega⟩, rfl⟩
  have key : ∀ (i : Fin 8) (h : Fin 14), 11 ≤ h.val → lineP i h = 0 := by decide
  exact key i h h1

/-! ### The lines on the path -/

/-- The square of the momentum of the massive photon. -/
noncomputable def heavySq (F : Fin 2) (x : Point) : ℂ :=
  (formU 1).lineAt (gramAt path 2 x) (heavyLine F)

/-- The factor on the path. -/
noncomputable def facP (F : Fin 2) (T : ℝ) (x : Point) : ℂ := heavyFac F T (gramAt path 2 x)

theorem facP_eq (F : Fin 2) (T : ℝ) (x : Point) :
    facP F T x = heavySq F x / (heavySq F x + T) := rfl

theorem norm_factor_le {z : ℂ} (hT : 0 < T) (hz : 0 ≤ z.re) : ‖z / (z + T)‖ ≤ 1 := by
  rw [norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith

theorem ae_heavySq {M : ℝ} (hM : 1 / 2 < M) {d : ℝ} :
    ∀ᵐ x ∂dimMeasure d 2, ∀ a : Fin 15, 0 < powers (topU i) a →
      0 < ((formU M).lineAt (gramAt path 2 x) a).re := path_pos_powers hM (isTerm_topU i)

theorem powers_heavy : ∀ (F : Fin 2) (i : Fin 8), powers (topU i) (heavyLine F) = 1 := by decide

/-- The line of the union for each line of the family. -/
def lineOf : Fin 14 → Fin 15 := ![0, 1, 2, 4, 5, 9, 10, 11, 12, 0, 0, 0, 0, 0]

theorem lineA_re {G : Fin 5 → Fin 5 → ℂ} (hG : ∀ a b, G a b = G b a) (h : Fin 14)
    (h9 : h.val < 9) : (formA F T).lineAt G h =
      (formU 1).lineAt G (lineOf h) + (if h = heavyVar F then (T : ℂ) else 0) := by
  rw [lineAt_formA F T hG, lineAt_eq 1 hG]
  fin_cases F <;> fin_cases h <;>
    first
    | exact absurd h9 (by decide)
    | simp [valuesA, valuesU, lineOf, heavyVar]

theorem lineP_lineOf : ∀ (i : Fin 8) (h : Fin 14), 0 < lineP i h →
    h.val < 9 ∧ 0 < powers (topU i) (lineOf h) := by decide

/-- The real parts of the lines. -/
theorem prod_heavy_re (F : Fin 2) (T : ℝ) (i : Fin 8) {G : Fin 5 → Fin 5 → ℂ}
    (hG : ∀ a b, G a b = G b a) : ((formU 1).lineAt G (heavyLine F)).re *
      ∏ h, ((formA F T).lineAt G h).re ^ lineP i h =
        (((formU 1).lineAt G (heavyLine F)).re + T) *
          ∏ h, ((formU 1).lineAt G h).re ^ powers (topU i) h := by
  have e (h : Fin 14) : ((formA F T).lineAt G h).re ^ lineP i h =
      (((formU 1).lineAt G (lineOf h)).re + (if h = heavyVar F then T else 0)) ^ lineP i h := by
    rcases Nat.eq_zero_or_pos (lineP i h) with h0 | h0
    · rw [h0, pow_zero, pow_zero]
    · rw [lineA_re hG h (lineP_lineOf i h h0).1, Complex.add_re]
      congr 2
      split_ifs <;> simp
  simp only [e, powers_topU]
  generalize (fun h => ((formU 1).lineAt G h).re) = f
  fin_cases F <;> simp [Fin.prod_univ_succ, lineP, lineOf, heavyVar, heavyLine] <;> ring

theorem measurable_heavySq (F : Fin 2) : Measurable (heavySq F) :=
  measurable_lineAt (formU 1) 2 (measurable_pathShiftOn _) _

theorem measurable_facP (F : Fin 2) (T : ℝ) : Measurable (facP F T) :=
  (measurable_heavySq F).div ((measurable_heavySq F).add_const _)

/-- The square of a photon momentum does not contain the loop momentum. -/
theorem heavySq_reflect (F : Fin 2) (x : Point) : heavySq F (reflect 2 x) = heavySq F x := by
  have e (a b : Fin 5) (ha : a ≠ 2) (hb : b ≠ 2) :
      gramAt path 2 (reflect 2 x) a b = gramAt path 2 x a b := by
    simp only [gramAt, momAt_reflect x a ha, momAt_reflect x b hb]
  rw [heavySq, heavySq, lineAt_eq 1 (gramAt_symm _ _ _), lineAt_eq 1 (gramAt_symm _ _ _)]
  fin_cases F <;> simp [heavyLine, valuesU, e]

/-! ### The value as an integral -/

/-- **The value of a product is an integral on the path**, with the mean over the reflection of the
loop momentum. -/
theorem valA_eq_integral (F : Fin 2) (i : Fin 8) (hT : 0 < T) (hd : d ∈ Dims)
    (h1 : Integrable (fun x => frac d 1 (gramAt path 2 x) (topU i)) (dimMeasure d 2))
    (h2 : Integrable (fun x => ‖numer (d : ℂ) ((1 : ℝ) : ℂ) (gramAt path 2 x) (topU i)‖ /
        ∏ h, ((formU 1).lineAt (gramAt path 2 x) h).re ^ powers (topU i) h) (dimMeasure d 2)) :
    valA F T d i = ∫ x, facP F T x * mean d 1 (topU i) x ∂dimMeasure d 2 := by
  obtain ⟨f1, f2, f3, f4⟩ := formA_facts F hT (irr_of_dims hd)
  have hM : (1 : ℝ) / 2 < 1 := by norm_num
  have h0 := ae_heavySq (i := i) hM (d := d)
  have hsq : ∀ᵐ x ∂dimMeasure d 2, 0 < (heavySq F x).re := h0.mono fun x hx =>
    hx _ (by rw [powers_heavy]; exact one_pos)
  have hσ : ∃ C, ∀ x i, |path x i| ≤ C := ⟨1 / 2, abs_pathShiftOn_le _⟩
  have ef : ∀ᵐ x ∂dimMeasure d 2, (numA F T d i).aeval ((formA F T).lineAt (gramAt path 2 x)) /
      ∏ h, (formA F T).lineAt (gramAt path 2 x) h ^ lineP i h =
        facP F T x * frac d 1 (gramAt path 2 x) (topU i) := hsq.mono fun x hx =>
    frac_heavy F T d i (gramAt_symm path 2 x) (gramAt_ext path 2 x) fun h => by
      rw [heavySq, h, Complex.zero_re] at hx
      exact lt_irrefl _ hx
  have bd : ∀ᵐ x ∂dimMeasure d 2, ‖facP F T x‖ ≤ 1 := hsq.mono fun x hx =>
    norm_factor_le hT hx.le
  have i1 : Integrable (fun x => facP F T x * frac d 1 (gramAt path 2 x) (topU i))
      (dimMeasure d 2) := h1.bdd_mul (measurable_facP F T).aestronglyMeasurable bd
  have pos : ∀ᵐ x ∂dimMeasure d 2, ∀ h : Fin 14, 0 < lineP i h →
      0 < ((formA F T).lineAt (gramAt path 2 x) h).re := h0.mono fun x hx h hh => by
    obtain ⟨h9, h3⟩ := lineP_lineOf i h hh
    rw [lineA_re (gramAt_symm path 2 x) h h9, Complex.add_re]
    have := hx _ h3
    split_ifs
    · rw [Complex.ofReal_re]; linarith
    · simpa using this
  have i2 : Integrable (fun x => ‖(numA F T d i).aeval ((formA F T).lineAt (gramAt path 2 x))‖ /
      ∏ h, ((formA F T).lineAt (gramAt path 2 x) h).re ^ lineP i h) (dimMeasure d 2) := by
    refine h2.mono' ?_ ?_
    · have m1 (h : Fin 14) := measurable_lineAt (formA F T) 2 (measurable_pathShiftOn {0, 1, 3}) h
      have m2 : Measurable fun x =>
          (numA F T d i).aeval ((formA F T).lineAt (gramAt path 2 x)) := by
        simp only [aeval_numA F T d i (gramAt_symm path 2 _) (gramAt_ext path 2 _)]
        exact measurable_numer d 1 _
      exact (m2.norm.div (Finset.measurable_fun_prod _ fun h _ =>
        (Complex.measurable_re.comp (m1 h)).pow_const _)).aestronglyMeasurable
    · filter_upwards [h0, pos, hsq] with x hx hp hq
      have p0 (a : Fin 15) :
          0 < ((formU 1).lineAt (gramAt path 2 x) a).re ^ powers (topU i) a := by
        rcases Nat.eq_zero_or_pos (powers (topU i) a) with h3 | h3
        · rw [h3, pow_zero]; exact one_pos
        · exact pow_pos (hx a h3) _
      have p1 (a : Fin 14) : 0 < ((formA F T).lineAt (gramAt path 2 x) a).re ^ lineP i a := by
        rcases Nat.eq_zero_or_pos (lineP i a) with h3 | h3
        · rw [h3, pow_zero]; exact one_pos
        · exact pow_pos (hp a h3) _
      have q0 := Finset.prod_pos fun a (_ : a ∈ Finset.univ) => p0 a
      have q1 := Finset.prod_pos fun a (_ : a ∈ Finset.univ) => p1 a
      have e := prod_heavy_re F T i (gramAt_symm path 2 x)
      change 0 < ((formU 1).lineAt (gramAt path 2 x) (heavyLine F)).re at hq
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) q1.le),
        aeval_numA F T d i (gramAt_symm path 2 x) (gramAt_ext path 2 x)]
      refine div_le_div_of_nonneg_left (norm_nonneg _) q0 ?_
      refine le_of_mul_le_mul_left ?_ hq
      rw [e]
      nlinarith
  have h3 := integral_eq_polyVal (E := formA F T) (g := lines) (u := vecA F) hd.1 f1 f2 f3 f4 2
    (lineP_off i) (base_formA F i) (numA F T d i) (σ₀ := path) (σ := path)
    (measurable_pathShiftOn _) hσ (measurable_pathShiftOn _) hσ
    (pos.mono fun x hx a ha => (hx a ha).le) (i1.congr (ef.mono fun x hx => hx.symm)) pos i2
  rw [valA, h3, integral_congr_ae ef]
  have hr : MeasurePreserving (reflect 2) (dimMeasure d 2) (dimMeasure d 2) :=
    measurePreserving_reflect hd.1 2 2
  have e6 (x : Point) : facP F T (reflect 2 x) = facP F T x := by
    rw [facP_eq, facP_eq, heavySq_reflect]
  have h6 : Integrable (fun x => facP F T x * frac d 1 (gramAt path 2 (reflect 2 x)) (topU i))
      (dimMeasure d 2) := by
    have := (hr.integrable_comp i1.1).2 i1
    refine this.congr (.of_forall fun x => ?_)
    simp only [Function.comp_apply, e6]
  have h5 : ∫ x, facP F T x * frac d 1 (gramAt path 2 (reflect 2 x)) (topU i) ∂dimMeasure d 2 =
      ∫ x, facP F T x * frac d 1 (gramAt path 2 x) (topU i) ∂dimMeasure d 2 := by
    conv_rhs => rw [← hr.map_eq]
    rw [integral_map hr.aemeasurable (by rw [hr.map_eq]; exact i1.1)]
    exact integral_congr_ae (.of_forall fun x => by simp only [e6])
  have e7 (x : Point) : facP F T x * mean d 1 (topU i) x =
      (facP F T x * frac d 1 (gramAt path 2 x) (topU i) +
        facP F T x * frac d 1 (gramAt path 2 (reflect 2 x)) (topU i)) / 2 := by
    rw [mean]; ring
  simp only [e7]
  rw [integral_div, integral_add i1 h6, h5]
  ring

/-! ### The limit -/

/-- The mean of a product with a massive photon at `d = 4`. -/
noncomputable def heavyMean (F : Fin 2) (T : ℝ) (i : Fin 8) (k : Fin 4 → Fin 4 → ℝ) : ℂ :=
  facP F T (k, 0) * mean 4 1 (topU i) (k, 0)

/-- The factor is at most `1` in size for almost all momenta. -/
theorem ae_facP (F : Fin 2) (hT : 0 < T) :
    ∀ᵐ k : Fin 4 → Fin 4 → ℝ, ∀ t, ‖facP F T (k, t)‖ ≤ 1 := by
  filter_upwards [ae_all_iff.2 ae_momOf_ne_zero] with k hk t
  refine norm_factor_le hT (le_of_lt ?_)
  have h1 : ∀ F : Fin 2, ∃ a, linesU a = heavyLine F := by decide
  obtain ⟨a, ha⟩ := h1 F
  have := re_pos (M := 1) (by norm_num) a (k, t) (hk a)
  rwa [ha] at this

theorem integrable_heavyMean (F : Fin 2) (hT : 0 < T) (i : Fin 8) :
    Integrable (heavyMean F T i) := by
  have h := (meanBound (M := 1) (by norm_num) (isTerm_topU i)).integrable_four
  refine h.bdd_mul ?_ ((ae_facP F hT).mono fun k hk => hk 0)
  exact ((measurable_facP F T).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

/-- The factor is continuous where the additional component is zero. -/
theorem tendsto_facP (F : Fin 2) (hT : 0 < T) {k : Fin 4 → Fin 4 → ℝ}
    (hk : ∀ i, momOf (coefC i) k ≠ 0) :
    Tendsto (fun t : ℝ => facP F T (k, t)) (𝓝[>] 0) (𝓝 (facP F T (k, 0))) := by
  have h3 : Continuous fun t : ℝ => heavySq F (k, t) :=
    (continuous_line k (heavyLine F)).comp (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop)
  have h4 : heavySq F (k, 0) + T ≠ 0 := by
    have h5 : ∀ F : Fin 2, ∃ a, linesU a = heavyLine F := by decide
    obtain ⟨a, ha⟩ := h5 F
    have h6 := re_pos (M := 1) (by norm_num) a (k, 0) (hk a)
    rw [ha] at h6
    intro h0
    have := congrArg Complex.re h0
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    change 0 < (heavySq F (k, 0)).re at h6
    linarith
  exact ((h3.tendsto 0).div ((h3.tendsto 0).add_const _) h4).mono_left nhdsWithin_le_nhds

/-- A limit at the loop mass `1`. -/
theorem tendsto_unit {g : ℝ → ℝ → ℝ → ℂ} {a : ℂ} (h : Tendsto (fun z : (ℝ × ℝ) × ℝ =>
    g z.1.1 z.1.2 z.2) ((toFour ×ˢ 𝓝 1) ×ˢ 𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun z : ℝ × ℝ => g z.1 1 z.2) (toFour ×ˢ 𝓝[>] 0) (𝓝 a) := by
  have h2 : Tendsto (fun z : ℝ × ℝ => ((z.1, (1 : ℝ)), z.2)) (toFour ×ˢ 𝓝[>] 0)
      ((toFour ×ˢ 𝓝 1) ×ˢ 𝓝[>] 0) :=
    (tendsto_fst.prodMk tendsto_const_nhds).prodMk tendsto_snd
  exact h.comp h2

/-- **The value of a product tends to a convergent integral.** -/
theorem tendsto_valA (F : Fin 2) (hT : 0 < T) (i : Fin 8) :
    Tendsto (fun d => valA F T d i) toFour (𝓝 ((((Real.pi ^ 8)⁻¹ : ℝ) : ℂ) *
      ∫ k, heavyMean F T i k)) := by
  have hM : (1 : ℝ) / 2 < 1 := by norm_num
  have ht := isTerm_topU i
  obtain ⟨G, δ, H⟩ := (meanBound hM ht).majorant
  have hp := pathConv hM ht
  have hf : Tendsto (fun d : ℝ => (d, (1 : ℝ))) toFour (toFour ×ˢ 𝓝 1) :=
    tendsto_id.prodMk tendsto_const_nhds
  have bd := ae_halfSpace (ae_facP F hT)
  have H' : Majorant toFour (fun d x => facP F T x * mean d 1 (topU i) x) G δ :=
    ⟨H.pos, .of_forall fun d => ((measurable_facP F T).mul
      (measurable_mean d 1 (topU i))).aestronglyMeasurable, H.int, by
        filter_upwards [hf.eventually H.le] with d hd
        filter_upwards [hd, bd] with x h1 h2
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (h2.1 x.2)).trans h1⟩
  have hc : ∀ᵐ k : Fin 4 → Fin 4 → ℝ, Tendsto (fun z : ℝ × ℝ => facP F T (k, z.2) *
      mean z.1 1 (topU i) (k, z.2)) (toFour ×ˢ 𝓝[>] 0) (𝓝 (heavyMean F T i k)) := by
    filter_upwards [tendsto_mean hM ht, ae_all_iff.2 ae_momOf_ne_zero] with k h1 hk
    have h3 := (tendsto_facP F hT hk).comp (tendsto_snd (f := toFour) (g := 𝓝[>] (0 : ℝ)))
    have h4 : Tendsto (fun z : ℝ × ℝ => mean z.1 1 (topU i) (k, z.2)) (toFour ×ˢ 𝓝[>] 0)
        (𝓝 (mean 4 1 (topU i) (k, 0))) :=
      tendsto_unit (g := fun d M t => mean d M (topU i) (k, t)) h1
    exact h3.mul h4
  have key := H'.tendsto tendsto_id 2 hc
  push_cast at key ⊢
  refine key.congr' ?_
  filter_upwards [hf.eventually (hp.integrable_frac hM ht), hf.eventually hp, toFour_dims]
    with d h1 h2 h3
  exact (valA_eq_integral F i hT h3 h1 h2).symm

end QED.FourLoop.LoopA

end
