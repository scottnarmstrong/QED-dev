/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.PolarizationValueSum

/-!
# The functional of the inner photon at every external momentum

The contour of the loop momenta only allows external momenta with energy below the electron mass
`m`. Both polarizations are covariant under reflections, and every spacelike momentum, and the
light-like momentum `nullVec`, is the reflection of a momentum with energy below `m`. So the
functional, found at small energy, exists at all momenta of `DressedFunctionalStatement`
(`functional_of_low`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set Complex QED.WickModel QED.OrderNine QED.Graded
open QED.Dirac (reflect reflectMatrix)
open QED.GradedProof.RPi4
open QED.GradedProof.VP2 (rAct TCov repVA repVB repVC)
open QED.GradedProof.SE2 (nullVec dot_nullVec reflect_sub_self)
open QED.ChainPilot.KS (Physical)
open QED.ChainPilot.Marked.Coil.Panel.Photon.Distinct (density weight_int)
open QED.ChainPilot.Same.Folded (mass mass_pos supported)
open QED.Numerical.Level (cleared Agree)
open scoped Real

namespace QED.FourLoop.DressedLoop.PolarizationValue

noncomputable section

variable {X : Params} {D : Ct} {k : Fin 4 → ℝ} {μ ν : Fin 4}

/-- The functional at one external momentum, with one argument `z` for all indices. -/
structure RepresentsAll (X : Params) (D : Ct) (k : Fin 4 → ℝ) {Ω : Type} [MeasurableSpace Ω]
    (ρ : Measure Ω) (E : Fin 4 → Fin 4 → Ω → ℂ) (z : Ω → ℂ) (N : Ω → ℝ) (C : ℝ) : Prop where
  size : AEStronglyMeasurable N ρ
  at_index : ∀ μ ν, Represents X D k μ ν ρ (E μ ν) z N C

/-- **The interface statement at small energy.** It follows from `dressedLimitStatement` by
`low_of_limit`. -/
def LowFunctionalStatement : Prop :=
  ∀ (X : Params) (D : Ct), Physical X → lower X D → ∀ k : Fin 4 → ℝ,
    0 ≤ Minkowski.dot k k → |k 0| < X.m →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : SFinite ρ)
        (E : Fin 4 → Fin 4 → Ω → ℂ) (z : Ω → ℂ) (N : Ω → ℝ) (C : ℝ), RepresentsAll X D k ρ E z N C

/-! ### Linear combinations of weights -/

section Linear

variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {z : Ω → ℂ} {N : Ω → ℝ} {C : ℝ}
variable {ι : Type} [Fintype ι] {E : ι → Ω → ℂ}

theorem Weighs.comb [Nonempty ι] (h : ∀ i, Weighs ρ (E i) z N C) (hN : AEStronglyMeasurable N ρ)
    (c : ι → ℂ) : Weighs ρ (fun w => ∑ i, c i * E i w) z N C := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hm : AEStronglyMeasurable (fun w => ∑ i, c i * E i w) ρ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (h i).weight.const_mul (c i)
  refine ⟨(h i₀).nonneg, (h i₀).low, ?_, hm, (h i₀).arg⟩
  have hi : Integrable (fun w => ∑ i, ‖c i‖ * (‖E i w‖ / (1 + N w) ^ 2)) ρ :=
    integrable_finsetSum _ fun i _ => (h i).int.const_mul _
  refine hi.mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact (hm.norm.aemeasurable.div
      ((hN.aemeasurable.const_add 1).pow_const 2)).aestronglyMeasurable
  · have hn := (h i₀).nonneg w
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [← mul_div_assoc, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans_eq ?_) (by positivity)
    simp only [norm_mul]

theorem integral_comb {g : Ω → ℂ} (h : ∀ i, Integrable (fun w => E i w * g w) ρ) (c : ι → ℂ) :
    ∫ w, (∑ i, c i * E i w) * g w ∂ρ = ∑ i, c i * ∫ w, E i w * g w ∂ρ := by
  simp only [Finset.sum_mul, mul_assoc, ← integral_const_mul]
  exact integral_finsetSum _ fun i _ => (h i).const_mul _

/-- The functional at the photon with one electron pair is integrable over the bubble weight. -/
theorem Weighs.outer_int [SFinite ρ] {F : Ω → ℂ} (h : Weighs ρ F z N C) (hR : Regulated X) :
    Integrable (fun v => (density X v : ℂ) * ∫ w, F w * pairPhoton X (z w) (mass v) ∂ρ)
      QFT.Corner.μ := by
  have ha := lightSq_pos hR
  have hb := heavySq_pos hR
  obtain ⟨K, hK⟩ := h.pairing_bounded hR
  have hc := h.continuousOn_cube
  have hre := continuous_re.comp_continuousOn hc
  have him := continuous_im.comp_continuousOn hc
  have m1 := (aemeasurable_pairing hre ha hb).aemeasurable.complex_ofReal
  have m2 := (aemeasurable_pairing him ha hb).aemeasurable.complex_ofReal
  have hm : AEStronglyMeasurable (fun v => ∫ w, F w * pairPhoton X (z w) (mass v) ∂ρ)
      QFT.Corner.μ := by
    refine (m1.add (m2.const_mul I)).aestronglyMeasurable.congr ?_
    filter_upwards [QFT.Corner.inside] with v hv
    have hT := mass_pos hv
    refine Eq.trans ?_ (h.pairing ha hb hT).2.symm
    have l := pairingC_linear (continuous_ofReal.comp_continuousOn hre)
      (continuous_ofReal.comp_continuousOn him) 1 I ha hb hT
    have l' := pairingC_congr (f := cube ρ F z) (g := fun u =>
      1 * (ofReal ∘ re ∘ cube ρ F z) u + I * (ofReal ∘ im ∘ cube ρ F z) u) (fun u _ => by
        simp only [Function.comp_apply, one_mul]
        rw [mul_comm I]
        exact (re_add_im _).symm) ha hb hT
    refine Eq.trans ?_ (l'.trans l).symm
    rw [one_mul]
    exact congrArg₂ (· + ·) (pairingC_ofReal (re ∘ cube ρ F z) _ _ _).symm
      (congrArg (I * ·) (pairingC_ofReal (im ∘ cube ρ F z) _ _ _).symm)
  refine ((weight_int hR).norm.mul_const K).mono'
    ((weight_int hR).aestronglyMeasurable.aemeasurable.complex_ofReal.aestronglyMeasurable.mul hm)
    ?_
  filter_upwards [QFT.Corner.inside] with v hv
  rw [norm_mul, norm_real]
  have := supported hv
  exact mul_le_mul_of_nonneg_left (hK _ (by linarith)) (norm_nonneg _)

end Linear

/-! ### Covariance of the two polarizations -/

/-- The coefficients of a reflection on two indices. -/
def twoSided (a : Fin 4 → ℝ) (μ ν : Fin 4) (p : Fin 4 × Fin 4) : ℂ :=
  ((reflectMatrix a μ p.1 : ℝ) : ℂ) * ((reflectMatrix a ν p.2 : ℝ) : ℂ)

theorem rAct_eq (a : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → ℂ) (μ ν : Fin 4) :
    rAct a W μ ν = ∑ p, twoSided a μ ν p * W p.1 p.2 := by
  rw [rAct, Fintype.sum_prod_type]
  rfl

/-- All counterterms are zero. -/
def noCt : Ct := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩

theorem twoLoopSum_reflect (h : Regulated X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r : Fin 4 → ℝ} (hr : Minkowski.dot r r ≠ 0) (hk : 0 ≤ Minkowski.dot k k) (μ ν : Fin 4) :
    twoLoopSum X a b (reflect r k) μ ν =
      ∑ p, twoSided r μ ν p * twoLoopSum X a b k p.1 p.2 := by
  let Y : Params := { X with mγ := a, Λ := b }
  have hm := h.hm
  have hg := Flavour.mass_ge h
  have h1 := block_charge h
  have h2 := block_mass h
  have hk' : -(2 * X.m) ^ 2 < Minkowski.dot k k := by nlinarith [pow_pos hm 2]
  have cA : TCov (2 * X.m) (wCl Y (flavors X) noCt repVA) :=
    tcov_limT (hasVPLim_VA Y (flavors X) _ leptonRep hm hg rep_idem h1 h2 ha hb)
  have cB : TCov (2 * X.m) (wCl Y (flavors X) noCt repVB) :=
    tcov_limT (hasVPLim_VB Y (flavors X) _ leptonRep hm hg rep_idem h1 h2 ha hb)
  have cC : TCov (2 * X.m) (wCl Y (flavors X) noCt repVC) :=
    tcov_limT (hasVPLim_VC Y (flavors X) _ leptonRep hm hg rep_idem h1 h2 ha hb)
  rw [wCl_VA_eq] at cA
  rw [wCl_VB_eq] at cB
  rw [wCl_VC_eq] at cC
  have eA := (congrFun (congrFun (cA r hr k hk') μ) ν).trans (rAct_eq _ _ _ _)
  have eB := (congrFun (congrFun (cB r hr k hk') μ) ν).trans (rAct_eq _ _ _ _)
  have eC := (congrFun (congrFun (cC r hr k hk') μ) ν).trans (rAct_eq _ _ _ _)
  refine (congrArg₂ _ (congrArg₂ _ eA eB) eC).trans ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [twoLoopSum, mul_add, mul_add]

/-- The limit of the graphs of the dressed polarization at a reflected momentum. -/
theorem dressed_reflect (h : Regulated X) (hD : lower X D) {r : Fin 4 → ℝ}
    (hr : Minkowski.dot r r ≠ 0) (hk : 0 ≤ Minkowski.dot k k) {L : Fin 4 → Fin 4 → ℂ}
    (hl : ∀ μ ν, Tendsto (fun ε => vacuumPolarizationSelPart { X with ε } (flavors X) D
      Shares.DressedSel 3 k μ ν) (𝓝[>] 0) (𝓝 (L μ ν))) (μ ν : Fin 4) :
    Tendsto (fun ε => vacuumPolarizationSelPart { X with ε } (flavors X) D
      Shares.DressedSel 3 (reflect r k) μ ν) (𝓝[>] 0) (𝓝 (∑ p, twoSided r μ ν p * L p.1 p.2)) := by
  have hu : PowerCounting.Uniform (flavors X) (cleared D 2) 2 :=
    fun x j hj => PowerCounting.cleared_uniform hD (flavors X) x j (by omega)
  have hs : Shares.Irreducible Shares.DressedSel := fun _ _ h => h.1
  have hp : -(PowerCounting.lightRadius X) ^ 2 < Minkowski.dot k k :=
    (neg_neg_of_pos (sq_pos_of_pos (PowerCounting.radius_pos h))).trans_le hk
  have hp' : -(PowerCounting.lightRadius X) ^ 2 < Minkowski.dot (reflect r k) (reflect r k) := by
    rwa [QED.Dirac.dot_reflect hr]
  have ha : Agree (cleared D 2) D 1 :=
    ⟨fun f j hj => (Numerical.Level.below D 2 0).1 f j (by omega),
      fun j hj => (Numerical.Level.below D 2 0).2 j (by omega)⟩
  have ht (q : Fin 4 → ℝ) (hq : -(PowerCounting.lightRadius X) ^ 2 < Minkowski.dot q q)
      (α β : Fin 4) : Tendsto (fun ε => vacuumPolarizationSelPart { X with ε } (flavors X) D
        Shares.DressedSel 3 q α β) (𝓝[>] 0)
        (𝓝 (Shares.lightAt X (cleared D 2) Shares.DressedSel q α β)) :=
    (Shares.light_tendsto h hu hs hq α β).congr fun ε =>
      Shares.dressed_congr ha { X with ε } q α β
  have he (α β : Fin 4) : Shares.lightAt X (cleared D 2) Shares.DressedSel k α β = L α β :=
    tendsto_nhds_unique (ht k hp α β) (hl α β)
  have hc := (congrFun (congrFun (Shares.light_covariant h hu hs r hr k hp) μ) ν).trans
    (rAct_eq _ _ _ _)
  simp only [he] at hc
  exact hc ▸ ht _ hp' μ ν

/-! ### Transport -/

/-- **The functional at a reflected momentum.** -/
theorem RepresentsAll.reflect {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [SFinite ρ]
    {E : Fin 4 → Fin 4 → Ω → ℂ} {z : Ω → ℂ} {N : Ω → ℝ} {C : ℝ}
    (hr : RepresentsAll X D k ρ E z N C) (h : Regulated X) (hD : lower X D)
    {r : Fin 4 → ℝ} (h0 : Minkowski.dot r r ≠ 0) (hk : 0 ≤ Minkowski.dot k k) (μ ν : Fin 4) :
    Represents X D (reflect r k) μ ν ρ (fun w => ∑ p, twoSided r μ ν p * E p.1 p.2 w) z N C := by
  have hw (p : Fin 4 × Fin 4) := (hr.at_index p.1 p.2).weighs
  refine ⟨Weighs.comb hw hr.size _, fun a b ha hab => ?_, ?_⟩
  · have hb := ha.trans hab
    have hm := pow_pos h.hm 2
    rw [twoLoopSum_reflect h ha hb h0 hk, integral_comb (E := fun p : Fin 4 × Fin 4 => E p.1 p.2)
      fun p => (hw p).pair_int (div_pos (pow_pos ha 2) hm) (div_pos (pow_pos hb 2) hm)]
    exact Finset.sum_congr rfl fun p _ => by rw [(hr.at_index p.1 p.2).pair a b ha hab]
  · refine (dressed_reflect h hD h0 hk (fun α β => (hr.at_index α β).dressed) μ ν).trans
      (le_of_eq ?_)
    congr 1
    have e1 : ∀ᵐ v ∂QFT.Corner.μ, (density X v : ℂ) *
        ∫ w, (∑ p, twoSided r μ ν p * E p.1 p.2 w) * pairPhoton X (z w) (mass v) ∂ρ =
        ∑ p, twoSided r μ ν p * ((density X v : ℂ) *
          ∫ w, E p.1 p.2 w * pairPhoton X (z w) (mass v) ∂ρ) := by
      filter_upwards [QFT.Corner.inside] with v hv
      have hi (p : Fin 4 × Fin 4) :
          Integrable (fun w => E p.1 p.2 w * pairPhoton X (z w) (mass v)) ρ :=
        ((hw p).pairing (lightSq_pos h) (heavySq_pos h) (mass_pos hv)).1
      rw [integral_comb (E := fun p : Fin 4 × Fin 4 => E p.1 p.2) hi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [integral_congr_ae e1, integral_finsetSum _ fun p _ => ((hw p).outer_int h).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul]
    ring

/-- Every momentum of the interface statement is the reflection of one with small energy. -/
theorem exists_low {m : ℝ} (hm : 0 < m) (hk : 0 < Minkowski.dot k k ∨ k = nullVec) :
    ∃ q r : Fin 4 → ℝ, 0 ≤ Minkowski.dot q q ∧ |q 0| < m ∧ Minkowski.dot r r ≠ 0 ∧
      reflect r q = k := by
  rcases hk with hk | rfl
  · set s := √(Minkowski.dot k k)
    have hs : 0 < s := Real.sqrt_pos.mpr hk
    have hs2 : s ^ 2 = Minkowski.dot k k := Real.sq_sqrt hk.le
    have key (t : ℝ) (ht : t ^ 2 = Minkowski.dot k k) (hne : t * k 1 ≠ Minkowski.dot k k) :
        ∃ q r : Fin 4 → ℝ, 0 ≤ Minkowski.dot q q ∧ |q 0| < m ∧ Minkowski.dot r r ≠ 0 ∧
          reflect r q = k := by
      have hq : Minkowski.dot ![0, t, 0, 0] ![0, t, 0, 0] = Minkowski.dot k k := by
        rw [← ht]
        simp [Minkowski.dot_eq]
        ring
      have hd : Minkowski.dot (![0, t, 0, 0] - k) (![0, t, 0, 0] - k) ≠ 0 := by
        have : Minkowski.dot (![0, t, 0, 0] - k) (![0, t, 0, 0] - k) =
            2 * (Minkowski.dot k k - t * k 1) := by
          have h1 := hq
          simp only [Minkowski.dot_eq, Pi.sub_apply] at h1 ⊢
          simp at h1 ⊢
          linarith
        rw [this]
        exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne.symm)
      exact ⟨_, _, hq.symm ▸ hk.le, by simpa using hm, hd, reflect_sub_self hq hd⟩
    by_cases h1 : s * k 1 = Minkowski.dot k k
    · exact key (-s) (by rw [neg_sq, hs2]) (by rw [neg_mul, h1]; linarith)
    · exact key s hs2 h1
  · have hq : Minkowski.dot ![m / 2, -(m / 2), 0, 0] ![m / 2, -(m / 2), 0, 0] =
        Minkowski.dot nullVec nullVec := by
      rw [dot_nullVec]
      simp [Minkowski.dot_eq]
    have hd : Minkowski.dot (![m / 2, -(m / 2), 0, 0] - nullVec)
        (![m / 2, -(m / 2), 0, 0] - nullVec) ≠ 0 := by
      have : Minkowski.dot (![m / 2, -(m / 2), 0, 0] - nullVec)
          (![m / 2, -(m / 2), 0, 0] - nullVec) = 2 * m := by
        simp [Minkowski.dot_eq, nullVec]
        ring
      rw [this]
      positivity
    refine ⟨_, _, (hq.trans dot_nullVec).ge, ?_, hd, reflect_sub_self hq hd⟩
    change |m / 2| < m
    rw [abs_of_pos (half_pos hm)]
    exact half_lt_self hm

/-- **The functional at small energy gives the functional at all momenta.** -/
theorem functional_of_low (hf : LowFunctionalStatement) : DressedFunctionalStatement := by
  intro X D hX hD k hk μ ν
  obtain ⟨q, r, hq, hq0, hr, rfl⟩ := exists_low hX.hm hk
  obtain ⟨Ω, _, ρ, _, E, z, N, C, h⟩ := hf X D hX hD q hq hq0
  exact ⟨Ω, _, ρ, ‹_›, _, z, N, C, h.reflect hX.toRegulated hD hr hq μ ν⟩

end

end QED.FourLoop.DressedLoop.PolarizationValue

end
