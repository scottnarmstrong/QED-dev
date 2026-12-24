/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.BareSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The one-loop family `f1`: a sum of two divergent densities

The Lee–Pomeransky polynomial of the one-loop self-energy is `a + x + x ^ 2`, with the photon
parameter `a` and the electron parameter `x`. For `4 < d < 6` the densities in `a` of the labels
`(1, 1)` at `d` and `(1, 2)` at `d + 2` are both divergent at `a = 0`, and `ρ₁₁ - (d/2) ρ₁₂` is
integrable, by an integration by parts in `x` at fixed `a`.

* `f1_not_integrable`: `ρ₁₁` is not integrable for `4 < d`;
* `f1_bare_sum`: the integral of the difference is the same combination of the continued values.
-/

@[expose] public section

open MeasureTheory Set Filter Topology QED.DimReg.Sector QED.DimReg.LineCont QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The polynomial `a + x + x ^ 2`. -/
def f1FacetG : NPoly := [([0, 1], 1), ([0, 2], 1), ([1, 0], 1)]

/-- The three facets, the row `νₓ ≥ 0` and the degree row. -/
def f1FacetU : List (List ℤ) := [[-2, -1, 2], [-1, -1, 2], [0, 1, 0], [1, 0, 0], [1, 1, -1]]

theorem f1Facet_coneCheck : coneCheck 2 2 f1FacetG f1FacetU
    [([1, 1, -1], [[1, 0, 1], [0, 1, 1]]), ([-2, -1, 2], [])] = true := by decide +kernel

/-- **The facet family of `f1`.** -/
def f1Facet : FacetFamily 2 where
  G := f1FacetG
  U := f1FacetU
  w := ![1, 3]
  one_le_w := by decide
  h := 3
  one_le_h := by decide
  Lp := 2
  ne_nil := by decide
  coeff_pos := by decide +kernel
  deg := by decide +kernel
  valid := by decide +kernel
  zero_row := by decide +kernel
  slope := by decide +kernel
  complete := complete_of_coneCheck f1Facet_coneCheck

/-- The split `U = x + a`, `Φ = x ^ 2`. -/
def f1Split : f1Facet.Split where
  l := 1
  U := [([0, 1], 1), ([1, 0], 1)]
  Φ := [([0, 2], 1)]
  perm := by decide +kernel
  Lp_eq := rfl
  ne_nil := by decide
  degU := by decide +kernel
  degΦ := by decide +kernel
  degRow := by decide +kernel

/-- The variable `0` is the photon parameter, the variable `1` the electron parameter. -/
def f1E : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm

theorem f1_elim (a y : Fin 1 → ℝ) : Sum.elim a y ∘ f1E = ![a 0, y 0] := by
  funext i
  fin_cases i <;> rfl

theorem f1_U (a x : ℝ) : f1Split.U.eval ![a, x] = a + x := by
  simp [f1Split, NPoly.eval, mono, add_comm]

theorem f1_Φ (a x : ℝ) : f1Split.Φ.eval ![a, x] = x ^ 2 := by
  simp [f1Split, NPoly.eval, mono]

/-- The Schwinger density of `f1`. -/
noncomputable def f1Fn (p q : ℤ) (d a x : ℝ) : ℝ :=
  a ^ (p - 1) * x ^ (q - 1) * (a + x) ^ (-(d / 2)) * Real.exp (-(x ^ 2 / (a + x)))

theorem f1_schw (p q : ℤ) (d : ℝ) (a y : Fin 1 → ℝ) :
    f1Split.schw ![p, q] d (Sum.elim a y ∘ f1E) = (f1Fn p q d (a 0) (y 0) : ℂ) := by
  rw [f1_elim, FacetFamily.Split.schw, f1_U, f1_Φ]
  simp [f1Fn]

theorem f1_integrableOn_one {g : ℝ → ℂ} :
    IntegrableOn (fun y : Fin 1 → ℝ => g (y 0)) (orth (Fin 1)) ↔ IntegrableOn g (Ioi 0) := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).integrableOn_comp_preimage
    (MeasurableEquiv.measurableEmbedding _) (f := g) (s := Ioi 0)
  have hs : MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi 0 = orth (Fin 1) := by
    ext y
    simp [mem_orth]
  rwa [hs] at h

theorem f1_integral_one (g : ℝ → ℂ) :
    ∫ y in orth (Fin 1), g (y 0) = ∫ x in Ioi 0, g x := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) g (Ioi 0)
  have hs : MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹' Ioi 0 = orth (Fin 1) := by
    ext y
    simp [mem_orth]
  rwa [hs] at h

theorem f1_rho (p q : ℤ) (d : ℝ) (a : Fin 1 → ℝ) : f1Split.rho f1E ![p, q] d a =
    ((∫ x in Ioi 0, f1Fn p q d (a 0) x : ℝ) : ℂ) := by
  simp only [FacetFamily.Split.rho, f1_schw]
  rw [f1_integral_one fun x => (f1Fn p q d (a 0) x : ℂ), integral_complex_ofReal]

theorem f1_hU : ∀ a ∈ orth (Fin 1), ∃ m > 0, ∀ y ∈ orth (Fin 1),
    m ≤ f1Split.U.eval (Sum.elim a y ∘ f1E) := fun a ha =>
  ⟨a 0, mem_orth.1 ha 0, fun y hy => by
    rw [f1_elim, f1_U]
    linarith [mem_orth.1 hy 0]⟩

theorem f1_hΦ : ∃ c > 0, ∀ a ∈ orth (Fin 1), ∀ y ∈ orth (Fin 1), ∑ j, y j ≤
    c * (f1Split.Φ.eval (Sum.elim a y ∘ f1E) / f1Split.U.eval (Sum.elim a y ∘ f1E) +
      ∑ i, a i) := ⟨1, one_pos, fun a ha y hy => by
  have h1 := mem_orth.1 ha 0
  have h2 := mem_orth.1 hy 0
  rw [f1_elim, f1_U, f1_Φ, one_mul, Fin.sum_univ_one, Fin.sum_univ_one, ← sub_le_iff_le_add,
    le_div_iff₀ (add_pos h1 h2)]
  nlinarith⟩

theorem f1_integrable {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) {d : ℝ} (hd : 0 < d) {a : ℝ}
    (ha : 0 < a) : IntegrableOn (f1Fn p q d a) (Ioi 0) := by
  obtain ⟨c, hc, h⟩ := f1_hΦ
  have ha' : (fun _ => a) ∈ orth (Fin 1) := mem_orth.2 fun _ => ha
  have h1 := f1Split.integrableOn_fixed f1E (n := ![p, q]) (by simp [Fin.forall_fin_two, hp, hq])
    hd ha' (f1_hU _ ha') ⟨c, hc, h _ ha'⟩
  simp only [f1_schw] at h1
  simpa using (f1_integrableOn_one (g := fun x => (f1Fn p q d a x : ℂ))).1 h1 |>.re

/-- **Integration by parts in the electron parameter** at fixed photon parameter. -/
theorem f1_parts {d : ℝ} (hd : 0 < d) {a : Fin 1 → ℝ} (ha : a ∈ orth (Fin 1)) :
    f1Split.rho f1E ![1, 1] d a - d / 2 * f1Split.rho f1E ![1, 2] (d + 2) a =
      2 * f1Split.rho f1E ![1, 3] (d + 2) a - f1Split.rho f1E ![1, 4] (d + 2 + 2) a := by
  have h0 := mem_orth.1 ha 0
  have i1 := f1_integrable le_rfl (q := 1) (by simp) hd h0
  have hd2 : 0 < d + 2 := by linarith
  have i2 := (f1_integrable le_rfl (q := 2) (by simp) hd2 h0).const_mul (d / 2)
  have i3 := (f1_integrable le_rfl (q := 3) (by simp) hd2 h0).const_mul 2
  have i4 := f1_integrable le_rfl (q := 4) (by simp) (by linarith : 0 < d + 2 + 2) h0
  have hder : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (f1Fn 1 2 d (a 0)) (f1Fn 1 1 d (a 0) x -
      d / 2 * f1Fn 1 2 (d + 2) (a 0) x - 2 * f1Fn 1 3 (d + 2) (a 0) x +
        f1Fn 1 4 (d + 2 + 2) (a 0) x) x := fun x hx => by
    have hs : 0 < a 0 + x := add_pos_of_pos_of_nonneg h0 hx
    have h1 := (hasDerivAt_id' x).const_add (a 0)
    have h2 := ((hasDerivAt_id' x).mul (h1.rpow_const (p := -(d / 2)) (Or.inl hs.ne'))).mul
      (((hasDerivAt_pow 2 x).div h1 hs.ne').neg.exp)
    refine (h2.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
    · simp [f1Fn]
    · rw [Real.rpow_sub_one hs.ne']
      simp only [f1Fn, show -((d + 2) / 2) = -(d / 2) - 1 by ring,
        show -((d + 2 + 2) / 2) = -(d / 2) - 1 - 1 by ring, Real.rpow_sub_one hs.ne']
      norm_num [zpow_ofNat]
      field_simp
      ring
  have i5 := ((i1.sub i2).sub i3).add i4
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' hder i5
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x hx => hder x hx.out.le) i5
      (f1_integrable le_rfl (by simp) hd h0))
  have e1 := integral_add ((i1.sub i2).sub i3) i4
  have e2 := integral_sub (i1.sub i2) i3
  simp only [Pi.sub_apply] at e1 e2
  rw [e1, e2, integral_sub i1 i2, integral_const_mul, integral_const_mul,
    show f1Fn 1 2 d (a 0) 0 = 0 by simp [f1Fn]] at h1
  simp only [f1_rho]
  exact_mod_cast (by linarith : (_ : ℝ) = _)

theorem f1_slack {n : Fin 2 → ℤ} {d : ℝ} (h1 : 0 < d - 2 * n 0 - n 1)
    (h2 : 0 < n 0 + n 1 - d / 2) (hn : ∀ i, 1 ≤ n i) : ∀ u ∈ f1Facet.U, 0 < slackR u n d := by
  have h3 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn 0
  have h4 : (1 : ℝ) ≤ n 1 := by exact_mod_cast hn 1
  intro u hu
  simp only [f1Facet, f1FacetU, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    simp [slackR, Fin.sum_univ_two] <;> first | linarith | linarith [hn 0, hn 1]

/-- For `4 < d` the density of the label `(1, 1)` is not integrable. -/
theorem f1_not_integrable {d : ℝ} (h4 : 4 < d) :
    ¬ IntegrableOn (f1Split.rho f1E ![1, 1] d) (orth (Fin 1)) := fun h => by
  have hrho : f1Split.rho f1E ![1, 1] d =
      fun a => ((∫ x in Ioi 0, f1Fn 1 1 d (a 0) x : ℝ) : ℂ) := funext (f1_rho 1 1 d)
  rw [hrho] at h
  have h1 := (IntegrableOn.mono_set ((f1_integrableOn_one (g := fun a =>
    ((∫ x in Ioi 0, f1Fn 1 1 d a x : ℝ) : ℂ))).1 h)
      (t := Ioi 0) (s := Ioo 0 1) Ioo_subset_Ioi_self).norm
  have hC : 0 < (2 : ℝ) ^ (-(d / 2)) * Real.exp (-1) := by positivity
  have hle : ∀ a ∈ Ioo (0 : ℝ) 1, 2 ^ (-(d / 2)) * Real.exp (-1) * a ^ (1 - d / 2) ≤
      ∫ x in Ioi 0, f1Fn 1 1 d a x := fun a ha => by
    have hi := f1_integrable le_rfl (q := 1) (by simp) (by linarith : 0 < d) ha.1
    have hsub : Ioc 0 a ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
    have h2 : ∫ _x in Ioc 0 a, (2 * a) ^ (-(d / 2)) * Real.exp (-1) ≤
        ∫ x in Ioc 0 a, f1Fn 1 1 d a x :=
      setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub) measurableSet_Ioc
        fun x hx => by
          have hs : 0 < a + x := add_pos ha.1 hx.1
          simp only [f1Fn, sub_self, zpow_zero, one_mul]
          refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hs (by linarith [hx.2]) (by linarith))
            (Real.exp_le_exp.2 (neg_le_neg ((div_le_one hs).2 ?_))) (Real.exp_pos _).le
            (Real.rpow_pos_of_pos hs _).le
          nlinarith [hx.1, hx.2, ha.1, ha.2]
    refine le_trans (le_of_eq ?_) (h2.trans (setIntegral_mono_set hi ?_ hsub.eventuallyLE))
    · rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ha.1.le, Real.mul_rpow two_pos.le ha.1.le, sub_eq_add_neg,
        Real.rpow_add ha.1, Real.rpow_one, smul_eq_mul]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have := add_pos ha.1 hx.out
      simp only [f1Fn, sub_self, zpow_zero, one_mul, Pi.zero_apply]
      positivity
  have h3 : IntegrableOn (fun a : ℝ => a ^ (1 - d / 2)) (Ioo 0 1) := by
    refine Integrable.mono' (h1.const_mul (2 ^ (-(d / 2)) * Real.exp (-1))⁻¹)
      (measurable_id.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos ha.1 _).le, le_inv_mul_iff₀ hC, Complex.norm_real]
    exact (hle a ha).trans (le_abs_self _)
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h3]

/-- **The lemma for bare densities, at one loop.** Both densities on the right are divergent at
`a = 0`; the integral of their combination is the combination of the continued values. -/
theorem f1_bare_sum {d : ℝ} (hd : Irr d) (h4 : 4 < d) (h6 : d < 6) :
    (Real.Gamma (d / 2) / Real.Gamma (d - 2) * f1Facet.Jline ![1, 1] d 0 -
      d / 2 * (Real.Gamma (d / 2 + 1) / Real.Gamma (d - 1) *
        f1Facet.Jline ![1, 2] ((d + 2 : ℝ) : ℂ) 0) : ℂ) =
      ∫ a in orth (Fin 1), (f1Split.rho f1E ![1, 1] d a -
        d / 2 * f1Split.rho f1E ![1, 2] (d + 2) a) := by
  have n1 : ∀ i, 1 ≤ (![1, 1] : Fin 2 → ℤ) i := by decide
  have n2 : ∀ i, 1 ≤ (![1, 2] : Fin 2 → ℤ) i := by decide
  have hd2 : Irr ((d + 2 : ℝ) : ℂ) := by simpa using hd.add_two
  have s1 : f1Split.s ![1, 1] d = d - 2 := by
    simp [FacetFamily.Split.s, f1Facet, Fin.sum_univ_two]; ring
  have s2 : f1Split.s ![1, 2] (d + 2) = d - 1 := by
    simp [FacetFamily.Split.s, f1Facet, Fin.sum_univ_two]; ring
  have v1 := f1Split.hasVal_rho f1E n1 hd (by linarith) (by rw [s1]; linarith) f1_hU f1_hΦ
  have v2 := f1Split.hasVal_rho f1E n2 hd2 (by linarith) (by rw [s2]; linarith) f1_hU f1_hΦ
  have i3 : IntegrableOn (f1Split.rho f1E ![1, 3] (d + 2)) (orth (Fin 1)) :=
    f1Split.integrableOn_rho f1E (by linarith)
      (f1_slack (by norm_num; linarith) (by norm_num; linarith) (by decide))
  have i4 : IntegrableOn (f1Split.rho f1E ![1, 4] (d + 2 + 2)) (orth (Fin 1)) :=
    f1Split.integrableOn_rho f1E (by linarith)
      (f1_slack (by norm_num; linarith) (by norm_num; linarith) (by decide))
  have hL := IntegrableOn.congr_fun ((i3.const_mul 2).sub i4)
    (fun a ha => (f1_parts (by linarith : 0 < d) ha).symm) measurableSet_orth
  have hv := ((v1.add (v2.const_mul (-(d / 2 : ℂ)))).congr fun a _ => by ring).unique
    (.of_integrableOn hL)
  rw [← hv, s1, s2, show (d + 2) / 2 = d / 2 + 1 by ring]
  ring

end QED.ThreeLoopE
