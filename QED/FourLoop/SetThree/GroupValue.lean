/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Results.GroupLimitThree
public import QED.FourLoop.SetThree.DensityReal
public import QED.FourLoop.SetThree.PhotonWeight
public import QED.FourLoop.SetThree.WeightDressed
import QED.FourLoop.Statement.KsProduct
import QED.Algebra.FormFactorProjector
import QED.LeptonProof.HMAssemblyAux
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficient of the four-loop group III as an integral

`coefficientIII` is an explicit integral over the Schwinger parameters `a = (a₀, a₁, a₂)` of the
three photons of the three-loop vertex without electron loops:

  `constantIII * ∫ (vpWeight a₀ + vpWeight a₁ + vpWeight a₂) * densityIII a`.

Here `densityIII a` is the three-loop vertex density with its counterterms at `d = 4`, and
`vpWeight` is the weight of the photon with one renormalized vacuum polarization.

**Proved without hypotheses:**
* the integral converges absolutely (`integrableOn_coefficientIII`), and so do the integrals
  `regulatedIII X` at fixed regulators (`integrableOn_regulatedIII`);
* `regulatedIII X` tends to `coefficientIII` when the regulators are removed, first those of the
  photons at fixed masses of the Pauli-Villars copies, then these masses (`regulatedIII_cutoffs`).

**Conditional:** `isGroupIIICoefficient_of_formula` says that group III contributes `coefficientIII`
to the coefficient of `(α/π)⁴`. Its hypotheses, which are not proved in this file, are
* `MetricFormula L`: at fixed regulators, the amplitude of group III without its longitudinal part
  `L` has the value `regulatedIII X`;
* `LongitudinalVanishes L`: the longitudinal part does not contribute to the form factor `F₂` in
  the limit.

Both hypotheses are about the Pauli form factor `F₂` only. Nothing is said about `F₁`; in
particular the vertex of `L` may be a nonzero multiple of `γ^μ` (`restValue_zero_of_gamma`).

The theorem `isOrderNinePartsLimit_III` (GroupTheorem.lean) has no hypothesis. It does not use
these two statements: the metric and the longitudinal rows are compared only near the rest pair
(AssemblyGroup.lean).

The number `constantIII` is that of the three-loop vertex. That it is also the right number here is
proved as part of `isOrderNinePartsLimit_III`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open QED.WickModel (Params)
open QED.OrderNine
open QED.ThreeLoopE QED.DimReg.DilVal
open QED.ChainProof.SetECrossDom (crossB)
open QED.ChainPilot.KS (VertexValue controlAt Physical)

namespace QED.FourLoop.SetThree

/-! ### The value at fixed regulators -/

/-- The amplitude `Y` has the value `A` at the fixed regulators `X`: for all counterterms
renormalized on shell, first `ε → 0⁺`, then the momentum transfer tends to `0` on the mass shell.
The value is that of `256 π⁸ F₂ / e⁸`. The limit `ε → 0⁺` of the vertex has to exist and to have
form factors `(F₁, F₂)`; the value of `F₁` is not restricted. -/
def RestValue (Y : Amplitude) (X : Params) (A : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → controlAt Y X fun z => ‖z - (A : ℂ)‖ < η

theorem controlAt_mono {Y : Amplitude} {X : Params} {G H : ℂ → Prop} (h : ∀ z, G z → H z)
    (hY : controlAt Y X G) : controlAt Y X H := by
  refine ⟨hY.1, fun D hD => ?_⟩
  obtain ⟨Q, hQ, hq⟩ := hY.2 D hD
  refine ⟨Q, hQ, fun p' p hp => ⟨(hq p' p hp).1, fun V hV => ?_⟩⟩
  obtain ⟨h1, h2⟩ := (hq p' p hp).2 V hV
  exact ⟨h1, fun F hF => h _ (h2 F hF)⟩

/-- Two amplitudes with a value: the values add up. -/
theorem controlAt_add {Y Z : Amplitude} {X : Params} {G H K : ℂ → Prop}
    (h : ∀ x y, G x → H y → K (x + y)) (hY : controlAt Y X G) (hZ : controlAt Z X H) :
    controlAt (fun P D => Y P D + Z P D) X K := by
  refine ⟨hY.1, fun D hD => ?_⟩
  obtain ⟨Q, hQ, hq⟩ := hY.2 D hD
  obtain ⟨R, hR, hr⟩ := hZ.2 D hD
  refine ⟨min Q R, lt_min hQ hR, fun p' p ⟨a, b, c, d, e, f⟩ => ?_⟩
  obtain ⟨⟨V, hV⟩, h1⟩ := hq p' p ⟨a, b, c, d, e, f.trans_le (min_le_left _ _)⟩
  obtain ⟨⟨W, hW⟩, h2⟩ := hr p' p ⟨a, b, c, d, e, f.trans_le (min_le_right _ _)⟩
  have hs : Approaches (fun ε => Y X D p' p ε + Z X D p' p ε) (V + W) :=
    fun μ i j => (hV μ i j).add (hW μ i j)
  refine ⟨⟨V + W, hs⟩, fun U hU => ?_⟩
  obtain rfl : U = V + W :=
    funext fun μ => Matrix.ext fun i j => tendsto_nhds_unique (hU μ i j) (hs μ i j)
  obtain ⟨⟨F, hF⟩, h3⟩ := h1 V hV
  obtain ⟨⟨F', hF'⟩, h4⟩ := h2 W hW
  refine ⟨⟨F + F', QED.Lepton.Proof.HM.isFormFactorPair_add hF hF'⟩, fun E hE => ?_⟩
  have hd : QED.OneLoop.IsFormFactorPair X.e X.m p' p W (E + (-1 : ℂ) • F) := by
    have k := QED.Lepton.Proof.HM.isFormFactorPair_add hE
      (QED.Lepton.Proof.HM.isFormFactorPair_smul (-1) hF)
    have e : V + W + (-1 : ℂ) • V = W := by
      rw [neg_one_smul]; abel
    rwa [e] at k
  have k := h _ _ (h3 F hF) (h4 _ hd)
  have e : observable X F + observable X (E + (-1 : ℂ) • F) = observable X E := by
    simp only [observable, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  rwa [e] at k

theorem vertexValue_add {Y Z : Amplitude} {P : Params} {A B : ℝ} (hY : VertexValue Y P A)
    (hZ : VertexValue Z P B) : VertexValue (fun P D => Y P D + Z P D) P (A + B) := by
  intro η hη
  refine (hY _ (half_pos hη)).zip (hZ _ (half_pos hη)) fun X _ _ h1 h2 =>
    controlAt_add (fun x y hx hy => ?_) h1 h2
  have e : x + y - ((A + B : ℝ) : ℂ) = (x - A) + (y - B) := by push_cast; ring
  rw [e]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **From fixed regulators to the limit.** If `Y` has the value `v X` at all admissible regulators
`X`, and `v X` tends to `A` in the order of the cutoffs, then `Y` has the vertex value `A`. -/
theorem vertexValue_of_restValue {Y : Amplitude} {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m)
    {v : Params → ℝ} {A : ℝ} (hY : ∀ X, Physical X → RestValue Y X (v X))
    (hv : ∀ η : ℝ, 0 < η → Cutoffs P fun X => dist (v X) A < η) : VertexValue Y P A := by
  intro η hη
  refine (QED.ChainPilot.KS.physical he hm).zip (hv _ (half_pos hη)) fun X _ _ hX h =>
    controlAt_mono (fun z hz => ?_) (hY X hX.1 _ (half_pos hη))
  have e : z - (A : ℂ) = (z - v X) + ((v X - A : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, ← dist_eq_norm (v X) A]
  linarith

/-! ### The integrals -/

/-- The density of the three-loop vertex without electron loops, with its counterterms, at `d = 4`,
as a function of the Schwinger parameters of the three photons. The complex number
`crossB ctDens 4 a` is real (`crossB_four_im`). -/
noncomputable def densityIII (a : Fin 3 → ℝ) : ℝ := (crossB ctDens 4 a).re

/-- The constant in front of the integral, `1 / 3072`. It is that of the three-loop vertex. That it
is also the constant for one dressed photon is proved as part of `isOrderNinePartsLimit_III` in
GroupTheorem.lean. -/
noncomputable def constantIII : ℝ := 1 / 3072

/-- The constant of the three-loop vertex. -/
theorem constantIII_eq : (constantIII : ℂ) = QED.ThreeLoopE.SetEShp.setEConst 4 := by
  rw [QED.ThreeLoopE.SetEShp.setEConst_four, constantIII]

/-- The weights of the three photons at the regulators `X`: the renormalized vacuum polarization is
in the photon `i`, the two other photons are regulated propagators. -/
noncomputable def lineWeight (X : Params) (i : Fin 3) : Fin 3 → ℝ → ℝ :=
  Function.update (fun _ => ctReg (X.mγ / X.m) (X.Λ / X.m)) i
    (dressedWeight (X.M₁ / X.m) (X.M₂ / X.m) (X.mγ ^ 2 / X.m ^ 2) (X.Λ ^ 2 / X.m ^ 2))

/-- **The value of group III at fixed regulators**, as an integral for each of the three photons. -/
noncomputable def regulatedIII (X : Params) : ℝ :=
  constantIII * ∑ i, ∫ a in orth (Fin 3), photonRegulator Finset.univ (lineWeight X i) a *
    densityIII a

/-- **The coefficient of group III.** The integral converges absolutely
(`integrableOn_coefficientIII`). -/
noncomputable def coefficientIII : ℝ :=
  constantIII * ∫ a in orth (Fin 3), (∑ i, vpWeight (a i)) * densityIII a

theorem ofReal_densityIII {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3)) :
    (densityIII a : ℂ) = crossB ctDens 4 a :=
  Complex.ext rfl (by simpa using (crossB_four_im ha).symm)

theorem measurable_densityIII : Measurable densityIII :=
  Complex.measurable_re.comp measurable_crossB_four

theorem densityIII_perm (s : Equiv.Perm (Fin 3)) (a : Fin 3 → ℝ) :
    densityIII (a ∘ s) = densityIII a := by
  rw [densityIII, crossB_perm, densityIII]

/-- A weight that is bounded by the logarithms is integrable against the density. -/
theorem integrableOn_mul_densityIII {w : (Fin 3 → ℝ) → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable w (volume.restrict (orth (Fin 3))))
    (hb : ∀ a ∈ orth (Fin 3), |w a| ≤ C * photonLog a) :
    IntegrableOn (fun a => w a * densityIII a) (orth (Fin 3)) := by
  refine Integrable.mono' (crossB_four_photonLog_integrable.const_mul C)
    (hm.mul measurable_densityIII.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_orth).mono fun a ha => ?_)
  rw [norm_mul, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul (hb a ha) (Complex.abs_re_le_norm _) (norm_nonneg _)
    ((abs_nonneg _).trans (hb a ha))

/-- The limit of the weights under the integral against the density. -/
theorem tendsto_integral_mul_densityIII {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → (Fin 3 → ℝ) → ℝ} {W : (Fin 3 → ℝ) → ℝ} {C : ℝ}
    (hm : ∀ j, AEStronglyMeasurable (w j) (volume.restrict (orth (Fin 3))))
    (hb : ∀ᶠ j in l, ∀ a ∈ orth (Fin 3), |w j a| ≤ C * photonLog a)
    (hl : ∀ a ∈ orth (Fin 3), Tendsto (fun j => w j a) l (𝓝 (W a))) :
    Tendsto (fun j => ∫ a in orth (Fin 3), w j a * densityIII a) l
      (𝓝 (∫ a in orth (Fin 3), W a * densityIII a)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a => C * (photonLog a * ‖crossB ctDens 4 a‖))
    (.of_forall fun j => (hm j).mul measurable_densityIII.aestronglyMeasurable)
    (hb.mono fun j h => (ae_restrict_mem measurableSet_orth).mono fun a ha => ?_)
    (crossB_four_photonLog_integrable.const_mul C)
    ((ae_restrict_mem measurableSet_orth).mono fun a ha => (hl a ha).mul_const _)
  rw [norm_mul, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul (h a ha) (Complex.abs_re_le_norm _) (norm_nonneg _)
    ((abs_nonneg _).trans (h a ha))

theorem abs_vpWeight_le_log {t : ℝ} (ht : 0 < t) : |vpWeight t| ≤ 6 * (1 + |Real.log t|) :=
  le_of_tendsto (tendsto_vpWeightReg ht).abs (by
    rw [prod_atTop_atTop_eq]
    filter_upwards [eventually_ge_atTop ((1, 1) : ℝ × ℝ)] with M hM
    exact vpWeightReg_le_log hM.1 hM.2 t ht)

/-- A function of one photon parameter with a logarithmic bound. -/
private theorem le_photonLog {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t, 0 < t → |f t| ≤ C * (1 + |Real.log t|)) {a : Fin 3 → ℝ} (ha : a ∈ orth (Fin 3))
    (i : Fin 3) : |f (a i)| ≤ C * photonLog a :=
  (hf _ (mem_orth.1 ha i)).trans
    (mul_le_mul_of_nonneg_left (one_add_log_le_photonLog a i) hC)

theorem integrableOn_vpWeight_mul (i : Fin 3) :
    IntegrableOn (fun a => vpWeight (a i) * densityIII a) (orth (Fin 3)) :=
  integrableOn_mul_densityIII (C := 6)
    (measurable_vpWeight.comp (measurable_pi_apply i)).aestronglyMeasurable
    fun _ ha => le_photonLog (by norm_num) (fun _ ht => abs_vpWeight_le_log ht) ha i

/-- **The integral in `coefficientIII` converges absolutely.** -/
theorem integrableOn_coefficientIII :
    IntegrableOn (fun a => (∑ i, vpWeight (a i)) * densityIII a) (orth (Fin 3)) := by
  simp only [Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => integrableOn_vpWeight_mul i

theorem coefficientIII_eq_sum : coefficientIII =
    constantIII * ∑ i, ∫ a in orth (Fin 3), vpWeight (a i) * densityIII a := by
  rw [coefficientIII]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrableOn_vpWeight_mul i]

/-- **The three photons contribute equally.** -/
theorem coefficientIII_eq_three : coefficientIII =
    3 * constantIII * ∫ a in orth (Fin 3), vpWeight (a 0) * densityIII a := by
  have h (i : Fin 3) : ∫ a in orth (Fin 3), vpWeight (a i) * densityIII a =
      ∫ a in orth (Fin 3), vpWeight (a 0) * densityIII a := by
    let s : Equiv.Perm (Fin 3) := Equiv.swap 0 i
    have hs := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) s
    have e (x : Fin 3 → ℝ) : MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) s x = x ∘ s := by
      funext j
      obtain ⟨k, rfl⟩ := s.surjective j
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Function.comp_apply]
      exact congrArg x (Equiv.swap_apply_self 0 i k).symm
    have ho : MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) s ⁻¹' orth (Fin 3) =
        orth (Fin 3) := by
      ext x
      rw [mem_preimage, e, mem_orth, mem_orth]
      exact s.forall_congr_left (p := fun j => 0 < (x ∘ s) j) |>.trans (by simp [s])
    have k := hs.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
      (fun a => vpWeight (a 0) * densityIII a) (orth (Fin 3))
    rw [ho] at k
    simp only [e, densityIII_perm, Function.comp_apply, s, Equiv.swap_apply_left] at k
    exact k
  rw [coefficientIII_eq_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The limit of the regulators -/

/-- The product of the three weights, as a function of the four numbers on which it depends. -/
private noncomputable def lineProduct (M₁ M₂ a b : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  dressedWeight M₁ M₂ a b (x i) *
    ∏ j ∈ Finset.univ.erase i, (Real.exp (-(a * x j)) - Real.exp (-(b * x j)))

private theorem photonRegulator_lineWeight (X : Params) (i : Fin 3) (x : Fin 3 → ℝ) :
    photonRegulator Finset.univ (lineWeight X i) x =
      lineProduct (X.M₁ / X.m) (X.M₂ / X.m) (X.mγ ^ 2 / X.m ^ 2) (X.Λ ^ 2 / X.m ^ 2) i x := by
  rw [photonRegulator, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), lineProduct]
  congr 1
  · rw [lineWeight, Function.update_self]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [lineWeight, Function.update_of_ne (Finset.ne_of_mem_erase hj), ctReg, div_pow, div_pow]

private theorem aesm_lineProduct (M₁ M₂ a b : ℝ) (i : Fin 3) :
    AEStronglyMeasurable (lineProduct M₁ M₂ a b i) (volume.restrict (orth (Fin 3))) := by
  have h1 : AEStronglyMeasurable (fun x : Fin 3 → ℝ => dressedWeight M₁ M₂ a b (x i))
      (volume.restrict (orth (Fin 3))) :=
    ((measurable_dressedWeight M₁ M₂ a b).comp (measurable_pi_apply i)).aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_orth).mono fun x hx =>
        indicator_of_mem (mem_Ioi.2 (mem_orth.1 hx i)) _)
  have h2 : Measurable fun x : Fin 3 → ℝ =>
      ∏ j ∈ Finset.univ.erase i, (Real.exp (-(a * x j)) - Real.exp (-(b * x j))) :=
    Finset.measurable_fun_prod _ fun j _ => by fun_prop
  exact h1.mul h2.aestronglyMeasurable

private theorem lineProduct_le {M₁ M₂ a b : ℝ} (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (ha : 0 < a)
    (hab : a < b) (i : Fin 3) {x : Fin 3 → ℝ} (hx : x ∈ orth (Fin 3)) :
    |lineProduct M₁ M₂ a b i x| ≤ 432 * photonLog x := by
  rw [lineProduct, abs_mul, Finset.abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => ?_)).trans
      (le_photonLog (by norm_num) (fun t ht => dressedWeight_bound h₁ h₂ ha hab ht) hx i)
  have hj := mem_orth.1 hx j
  have h1 : Real.exp (-(b * x j)) ≤ Real.exp (-(a * x j)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hab.le hj.le))
  have h2 : Real.exp (-(a * x j)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha.le hj.le))
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  linarith [Real.exp_pos (-(b * x j))]

private theorem tendsto_lineProduct {M₁ M₂ : ℝ} (h₁ : 1 ≤ M₁) (h₂ : 1 ≤ M₂) (i : Fin 3)
    {x : Fin 3 → ℝ} (hx : x ∈ orth (Fin 3)) :
    Tendsto (fun p : ℝ × ℝ => lineProduct M₁ M₂ p.1 p.2 i x) (𝓝[>] 0 ×ˢ atTop)
      (𝓝 (vpWeightReg M₁ M₂ (x i))) := by
  have h (j : Fin 3) : Tendsto (fun p : ℝ × ℝ =>
      Real.exp (-(p.1 * x j)) - Real.exp (-(p.2 * x j))) (𝓝[>] 0 ×ˢ atTop) (𝓝 1) := by
    have c : Continuous fun a : ℝ => Real.exp (-(a * x j)) := by fun_prop
    have h1 : Tendsto (fun a : ℝ => Real.exp (-(a * x j))) (𝓝[>] 0) (𝓝 1) := by
      simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun b : ℝ => Real.exp (-(b * x j))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (mem_orth.1 hx j))
    simpa using (h1.comp tendsto_fst).sub (h2.comp tendsto_snd)
  simpa [lineProduct] using (tendsto_dressedWeight h₁ h₂ (mem_orth.1 hx i)).mul
    (tendsto_finsetProd (Finset.univ.erase i) fun j _ => h j)

private theorem physical_masses {X : Params} (h : Physical X) :
    1 ≤ X.M₁ / X.m ∧ 1 ≤ X.M₂ / X.m ∧ 0 < X.mγ ^ 2 / X.m ^ 2 ∧
      X.mγ ^ 2 / X.m ^ 2 < X.Λ ^ 2 / X.m ^ 2 := by
  have hm := h.hm
  have hg := h.hγ
  exact ⟨(one_le_div hm).2 h.h₁.le, (one_le_div hm).2 h.h₂.le, by positivity,
    div_lt_div_of_pos_right (pow_lt_pow_left₀ h.hL hg.le two_ne_zero) (by positivity)⟩

/-- **The integrals at fixed regulators converge absolutely.** -/
theorem integrableOn_regulatedIII {X : Params} (h : Physical X) (i : Fin 3) :
    IntegrableOn (fun a => photonRegulator Finset.univ (lineWeight X i) a * densityIII a)
      (orth (Fin 3)) := by
  obtain ⟨h1, h2, h3, h4⟩ := physical_masses h
  simp only [photonRegulator_lineWeight]
  exact integrableOn_mul_densityIII (aesm_lineProduct _ _ _ _ i)
    fun a ha => lineProduct_le h1 h2 h3 h4 i ha

private theorem photon_order : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 < p.2 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 := Ioo_mem_nhdsGT zero_lt_one
  filter_upwards [h1.prod_mk (eventually_gt_atTop (1 : ℝ))] with p h
  exact ⟨h.1.1, h.1.2.trans h.2⟩

/-- **The regulators are removed**: `regulatedIII` tends to `coefficientIII`, first `m_γ → 0` and
`Λ → ∞` at fixed masses of the Pauli-Villars copies, then these masses tend to infinity. -/
theorem regulatedIII_cutoffs {P : Params} (hm : 0 < P.m) {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => dist (regulatedIII X) coefficientIII < η := by
  simp only [regulatedIII, photonRegulator_lineWeight]
  rw [coefficientIII_eq_sum]
  refine cutoffs_of_limits hm (F := fun M₁ M₂ a b => constantIII *
    ∑ i, ∫ x in orth (Fin 3), lineProduct M₁ M₂ a b i x * densityIII x)
    (G := fun M₁ M₂ => constantIII *
      ∑ i, ∫ x in orth (Fin 3), vpWeightReg M₁ M₂ (x i) * densityIII x)
    (fun M₁ M₂ h₁ h₂ => ?_) ?_ hη
  · refine (tendsto_finsetSum _ fun i _ => ?_).const_mul _
    exact tendsto_integral_mul_densityIII (C := 432)
      (fun p => aesm_lineProduct M₁ M₂ p.1 p.2 i)
      (photon_order.mono fun p hp a ha => lineProduct_le h₁ h₂ hp.1 hp.2 i ha)
      fun a ha => tendsto_lineProduct h₁ h₂ i ha
  · refine (tendsto_finsetSum _ fun i _ => ?_).const_mul _
    refine tendsto_integral_mul_densityIII (C := 6)
      (w := fun (M : ℝ × ℝ) x => vpWeightReg M.1 M.2 (x i)) (W := fun x => vpWeight (x i))
      (fun M => ((measurable_vpWeightReg M.1 M.2).comp
        (measurable_pi_apply i)).aestronglyMeasurable) ?_
      fun a ha => tendsto_vpWeightReg (mem_orth.1 ha i)
    rw [prod_atTop_atTop_eq]
    filter_upwards [eventually_ge_atTop ((1, 1) : ℝ × ℝ)] with M hM a ha
    exact le_photonLog (by norm_num) (vpWeightReg_le_log hM.1 hM.2) ha i

/-! ### The group -/

/-- **The formula at fixed regulators for the metric part**, as a statement. It is a hypothesis of
`isGroupIIICoefficient_of_formula`; `isOrderNinePartsLimit_III` does not use it. `L` is
the longitudinal part of the amplitude `markedVertex` of group III. At all admissible regulators
`X`, `markedVertex` without `L` has the value `regulatedIII X`. This includes the claim that
the constant in front of the integral is `constantIII`. -/
def MetricFormula (L : Amplitude) : Prop :=
  ∀ X : Params, Physical X → RestValue (fun P D => markedVertex P D - L P D) X (regulatedIII X)

/-- **The longitudinal part does not contribute to `F₂` in the limit**, as a statement. It is a
hypothesis of `isGroupIIICoefficient_of_formula`; `isOrderNinePartsLimit_III` does not use it. The
form factor `F₁` of `L` need not vanish. -/
def LongitudinalVanishes (L : Amplitude) : Prop :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → VertexValue L P 0

/-- It suffices that the longitudinal part vanishes at all admissible regulators. -/
theorem longitudinalVanishes_of_restValue {L : Amplitude}
    (h : ∀ X : Params, Physical X → RestValue L X 0) : LongitudinalVanishes L :=
  fun _ he hm => vertexValue_of_restValue (v := fun _ => 0) he hm h fun _ hη =>
    ((QED.ChainPilot.KS.physical he hm).zip (QED.ChainPilot.KS.physical he hm)
      fun _ _ _ _ _ => (dist_self (0 : ℝ)).trans_lt hη)

/-- **A vertex that is a multiple of `γ^μ` on the mass shell** has the value `0`: it contributes to
the form factor `F₁` only. -/
theorem restValue_zero_of_gamma {L : Amplitude} {X : Params} (hX : Physical X)
    (h : ∀ D, lower X D → ∃ Q > 0, ∀ p' p, shell X.m Q p' p → ∃ V, ∃ c : ℂ,
      Approaches (L X D p' p) V ∧ QED.OneLoop.IsFormFactorPair X.e X.m p' p V (c, 0)) :
    RestValue L X 0 := by
  refine fun η hη => ⟨hX.toRegulated.lower_exists, fun D hD => ?_⟩
  obtain ⟨Q, hQ, h⟩ := h D hD
  refine ⟨Q, hQ, fun p' p hp => ?_⟩
  obtain ⟨V, c, hV, hc⟩ := h p' p hp
  refine ⟨⟨V, hV⟩, fun W hW => ?_⟩
  obtain rfl : W = V :=
    funext fun μ => Matrix.ext fun i j => tendsto_nhds_unique (hW μ i j) (hV μ i j)
  refine ⟨⟨_, hc⟩, fun F hF => ?_⟩
  have e := (QED.OneLoop.eq_formFactorProj_of_isFormFactorPair hX.he hX.hm.ne' hp.1 hp.2.1
    hp.2.2.2.2.1 hF).trans (QED.OneLoop.eq_formFactorProj_of_isFormFactorPair hX.he hX.hm.ne'
      hp.1 hp.2.1 hp.2.2.2.2.1 hc).symm
  simpa [observable, e] using hη

/-- **Group III, conditional.** If the formula at fixed regulators holds for the metric part, and
the longitudinal part `L` does not contribute to `F₂` in the limit, then group III contributes the
integral `coefficientIII` to the coefficient of `(α/π)⁴`. The theorem without hypotheses is
`isOrderNinePartsLimit_III` in GroupTheorem.lean. -/
theorem isGroupIIICoefficient_of_formula {L : Amplitude} (hM : MetricFormula L)
    (hL : LongitudinalVanishes L) : IsGroupIIICoefficient coefficientIII := by
  refine isGroupIIICoefficient_of_value fun P he hm => ?_
  have h := vertexValue_add (vertexValue_of_restValue he hm hM fun _ hη =>
    regulatedIII_cutoffs hm hη) (hL P he hm)
  simpa only [sub_add_cancel, add_zero] using h

/-- The same from one hypothesis on the whole amplitude `markedVertex`. -/
theorem isGroupIIICoefficient_of_restValue
    (h : ∀ X : Params, Physical X → RestValue markedVertex X (regulatedIII X)) :
    IsGroupIIICoefficient coefficientIII :=
  isGroupIIICoefficient_of_value fun _ he hm =>
    vertexValue_of_restValue he hm h fun _ hη => regulatedIII_cutoffs hm hη

/-- Under the same hypotheses `coefficientIII` is the only coefficient of group III. -/
theorem isGroupIIICoefficient_iff_of_formula {L : Amplitude} (hM : MetricFormula L)
    (hL : LongitudinalVanishes L) (A : ℝ) : IsGroupIIICoefficient A ↔ A = coefficientIII :=
  ⟨fun h => h.unique (isGroupIIICoefficient_of_formula hM hL),
    fun h => h ▸ isGroupIIICoefficient_of_formula hM hL⟩

end QED.FourLoop.SetThree

end
