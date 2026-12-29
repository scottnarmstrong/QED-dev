/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.WordHost
public import QED.FourLoop.SetThree.Num.LimitDim
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tables of values and the limit in the dimension

A table is a finite sum of products of hosts. If it is the density of a set at all photon parameters
(`ValueTable.Agrees`), its value is the integral of the density in dimension `d`, although the
integrals of the single terms may diverge (`ValueTable.Agrees.sum_eq_integral`). If the density has
an integrable bound, the coefficient of the set, which is defined with a photon mass and a cutoff in
four dimensions, is the limit of the value of the table for `d → 4`
(`ValueTable.Agrees.isGroupVSetCoefficient_iff`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open QED.DimReg (irrNearNeg)
open QED.DimReg.DilVal
open QED.DimReg.TwoLoopSESector (Irr)
open QED.FourLoop.ProperTime (dimBand)
open QED.FourLoop.SetThree.Num (toFour toFour_dims)
open QED.ThreeLoopE.SetEShp (setERegulator measurable_setERegulator
  norm_setERegulator_le tendsto_setERegulator)

namespace QED.FourLoop.GroupV

noncomputable section

/-- **A product of hosts** with disjoint photons, and a numerator for each host. -/
structure HostProduct where
  /-- The number of factors. -/
  n : ℕ
  /-- The hosts. -/
  base : Fin n → Host
  /-- The numerators, which depend on the dimension. -/
  poly : (i : Fin n) → ℝ → MvPolynomial (Fin (base i).K) ℝ
  /-- The names of the photons. -/
  names : (Σ i, Fin (base i).L) ≃ Photon

namespace HostProduct

variable (p : HostProduct)

/-- The product at fixed photon parameters. -/
def density (d : ℝ) (t : Times) : ℂ :=
  ∏ i, (p.base i).projected d (p.poly i d) (fun j => t (p.names ⟨i, j⟩))

/-- The value of the product: the product of the values of its factors. -/
def value (d : ℝ) : ℂ :=
  ∏ i, (p.base i).E.polyVal (p.base i).H d (-1) (p.base i).ν (p.poly i d)

end HostProduct

/-- **A table of values**: a finite sum of products of hosts with coefficients. -/
structure ValueTable where
  /-- The number of terms. -/
  n : ℕ
  /-- The products. -/
  term : Fin n → HostProduct
  /-- The coefficients, which depend on the dimension. -/
  coeff : Fin n → ℝ → ℂ

/-- The value of the table in dimension `d`. -/
def ValueTable.sum (P : ValueTable) (d : ℝ) := ∑ i, P.coeff i d * (P.term i).value d

/-- **The table is the density of set `s`** at all photon parameters, in all dimensions of the band.
-/
def ValueTable.Agrees (P : ValueTable) (W : WordValues) (s : SetIndex) : Prop :=
  ∀ d ∈ dimBand, ∀ t ∈ orth Photon, density W s d t = ∑ i, P.coeff i d * (P.term i).density d t

/-- The integral of the density of set `s` in four dimensions, without regulators. -/
def limitValue (W : WordValues) (s : SetIndex) := ∫ t in orth Photon, density W s 4 t

/-- **The density of set `s` has an integrable bound** that is the same in all dimensions of the
band,
and it converges to the density in four dimensions. -/
structure IsDominated (W : WordValues) (s : SetIndex) : Prop where
  dom : ∃ Q : Times → ℝ, IntegrableOn Q (orth Photon) ∧
    ∀ᵐ t ∂volume.restrict (orth Photon), ∀ d ∈ dimBand, ‖density W s d t‖ ≤ Q t
  meas : ∀ d ∈ dimBand, AEStronglyMeasurable (density W s d) (volume.restrict (orth Photon))
  cont : ∀ᵐ t ∂volume.restrict (orth Photon),
    Tendsto (fun ε : ℂ => density W s (4 - 2 * ε).re t) irrNearNeg (𝓝 (density W s 4 t))

/-- Split the coordinate blocks into the first block and the remaining blocks. -/
private def sigmaFinSplit {n : ℕ} (α : Fin (n + 1) → Type) :
    α 0 ⊕ (Σ i : Fin n, α i.succ) ≃ (Σ i : Fin (n + 1), α i) where
  toFun := Sum.elim (fun x => ⟨0, x⟩) (fun x => ⟨x.1.succ, x.2⟩)
  invFun := fun ⟨i, x⟩ =>
    Fin.cases (motive := fun j => α j → _) Sum.inl (fun j y => Sum.inr ⟨j, y⟩) i x
  left_inv := by rintro (x | ⟨i, x⟩) <;> simp
  right_inv := by
    rintro ⟨i, x⟩
    induction i using Fin.cases <;> simp

/-- The constant empty product has value one on the zero-dimensional orthant. -/
private theorem hasVal_one_of_isEmpty (α : Type) [Fintype α] [IsEmpty α] :
    HasVal (fun _ : α → ℝ => 1) 1 := by
  have horth : orth α = univ := by
    ext x
    simp [mem_orth]
  have hint : IntegrableOn (fun _ : α → ℝ => (1 : ℂ)) (orth α) := by
    rw [horth, integrableOn_univ, Measure.volume_pi_eq_dirac]
    exact integrable_const 1
  have hval : ∫ _ in orth α, (1 : ℂ) = 1 := by
    rw [horth, Measure.restrict_univ, Measure.volume_pi_eq_dirac, integral_dirac]
  have h := HasVal.of_integrableOn hint
  rwa [hval] at h

/-- The value of a finite product on disjoint coordinate blocks is the product of the values. -/
private theorem hasVal_block_prod {n : ℕ} (α : Fin n → Type) [∀ i, Fintype (α i)]
    (f : (i : Fin n) → (α i → ℝ) → ℂ) (v : Fin n → ℂ)
    (h : ∀ i, HasVal (f i) (v i)) :
    HasVal (fun t : (Σ i, α i) → ℝ => ∏ i, f i (fun j => t ⟨i, j⟩)) (∏ i, v i) := by
  classical
  induction n with
  | zero =>
    simpa only [Fintype.prod_empty] using hasVal_one_of_isEmpty (Σ i : Fin 0, α i)
  | succ n ih =>
    let e := sigmaFinSplit α
    have first (j : α 0) : e (Sum.inl j) = ⟨0, j⟩ := rfl
    have rest (i : Fin n) (j : α i.succ) : e (Sum.inr ⟨i, j⟩) = ⟨i.succ, j⟩ := rfl
    have htail := ih (fun i => α i.succ) (fun i => f i.succ) (fun i => v i.succ)
      (fun i => h i.succ)
    have hprod := (h 0).prod htail
    have hrenamed := hprod.comp_equiv e
    simpa only [Fin.prod_univ_succ, Function.comp_def, first, rest] using hrenamed

/-- Rename the disjoint product coordinates to the common photon labels. -/
theorem HostProduct.hasVal (p : HostProduct) {d : ℝ} (hd : d ∈ dimBand) (hIrr : Irr (d : ℂ)) :
    HasVal (p.density d) (p.value d) := by
  have h := hasVal_block_prod (fun i => Fin (p.base i).L)
    (fun i => (p.base i).projected d (p.poly i d))
    (fun i => (p.base i).E.polyVal (p.base i).H d (-1) (p.base i).ν (p.poly i d))
    (fun i => (p.base i).hasVal_projected hd hIrr (p.poly i d))
  exact h.comp_equiv p.names

/-- **The value of the table is the integral of the density**, whenever the density is integrable.
The
single terms need not be. -/
theorem ValueTable.Agrees.sum_eq_integral {W : WordValues} {s : SetIndex} {P : ValueTable}
    (hagrees : P.Agrees W s) {d : ℝ} (hd : d ∈ dimBand) (hIrr : Irr (d : ℂ))
    (hint : IntegrableOn (density W s d) (orth Photon)) : P.sum d = ∫ t in orth Photon,
        density W s d t := by
  have hsum := hint.congr_fun (hagrees d hd) measurableSet_orth
  exact (sum_val_eq_integral (fun i _ => (P.term i).hasVal hd hIrr) hsum).trans
    (setIntegral_congr_fun measurableSet_orth (hagrees d hd)).symm

/-- The affine change of variables takes the dimension filter to the required epsilon filter. -/
private theorem tendsto_epsilon :
    Tendsto (fun d : ℝ => (((4 - d) / 2 : ℝ) : ℂ)) toFour irrNearNeg := by
  unfold irrNearNeg
  refine tendsto_map.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : Continuous (fun d : ℝ => (4 - d) / 2) := by fun_prop
    simpa only [sub_self, zero_div] using (h.tendsto 4).mono_left
      (show toFour ≤ 𝓝 4 from nhdsWithin_le_nhds)
  · filter_upwards [toFour_dims] with d hd
    refine ⟨by linarith [hd.1], ?_⟩
    rw [show 4 - 2 * ((4 - d) / 2) = d by ring]
    exact hd.2.2

/-- Along the negative epsilon filter the dimensions are eventually in the band and irrational. -/
private theorem eventually_band_irr :
    ∀ᶠ ε : ℂ in irrNearNeg, (4 - 2 * ε).re ∈ dimBand ∧ Irr ((4 - 2 * ε).re : ℂ) := by
  unfold irrNearNeg
  refine eventually_map.2 ?_
  have hnear : ∀ᶠ e : ℝ in 𝓝 (0 : ℝ), -(1 / 32 : ℝ) < e := Ioi_mem_nhds (by norm_num)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with e he hnear
  change e < 0 ∧ Irrational (4 - 2 * e) at he
  have hre : (4 - 2 * (e : ℂ)).re = 4 - 2 * e := by simp [Complex.sub_re, Complex.mul_re]
  rw [hre]
  refine ⟨⟨by linarith [he.1], by linarith⟩, ?_⟩
  intro q hq
  exact he.2 ⟨q, by exact_mod_cast hq.symm⟩

/-- **The value of the table converges to the integral in four dimensions.** -/
theorem ValueTable.Agrees.tendsto_sum {W : WordValues} {s : SetIndex} {P : ValueTable}
    (hagrees : P.Agrees W s) (hdom : IsDominated W s) :
    Tendsto (fun ε : ℂ => P.sum (4 - 2 * ε).re) irrNearNeg (𝓝 (limitValue W s)) := by
  obtain ⟨Q, hQ, hbound⟩ := hdom.dom
  have : irrNearNeg.IsCountablyGenerated := by unfold irrNearNeg; infer_instance
  have hlim : Tendsto (fun ε : ℂ => ∫ t in orth Photon, density W s (4 - 2 * ε).re t)
      irrNearNeg (𝓝 (limitValue W s)) :=
    tendsto_integral_filter_of_dominated_convergence Q
      (eventually_band_irr.mono fun _ h => hdom.meas _ h.1)
      (eventually_band_irr.mono fun _ h => hbound.mono fun _ ht => ht _ h.1)
      hQ hdom.cont
  refine hlim.congr' (eventually_band_irr.mono fun ε h => ?_)
  exact (hagrees.sum_eq_integral h.1 h.2
    (hQ.mono' (hdom.meas _ h.1) (hbound.mono fun _ ht => ht _ h.1))).symm

/-- At dimension four the reference integrals converge under removal of both cutoffs. -/
private theorem reference_cutoffs {W : WordValues} {s : SetIndex} (hdom : IsDominated W s)
    (hEq : ∀ t ∈ orth Photon, density W s 4 t = density Reference.values s 4 t) {m : ℝ}
    (hm : 0 < m) :
    (∀ r, IntegrableOn (regulatedDensity Reference.values s m r) (orth Photon)) ∧
    Tendsto (regulatedValue Reference.values s m) (𝓝[>] 0 ×ˢ atTop) (𝓝 (limitValue W s)) := by
  have h4 : (4 : ℝ) ∈ dimBand := by constructor <;> norm_num
  have horth : ∀ᵐ t ∂volume.restrict (orth Photon), t ∈ orth Photon :=
    ae_restrict_mem measurableSet_orth
  have hae : density W s 4 =ᵐ[volume.restrict (orth Photon)] density Reference.values s 4 :=
    horth.mono hEq
  obtain ⟨Q, hQ, hbound⟩ := hdom.dom
  have hmeas (r : ℝ × ℝ) :
      AEStronglyMeasurable (regulatedDensity Reference.values s m r) (volume.restrict (orth Photon))
          :=
    (Complex.measurable_ofReal.comp (measurable_setERegulator _ m r)).aestronglyMeasurable.mul
      ((hdom.meas 4 h4).congr hae)
  have hregBound (r : ℝ × ℝ) :
      ∀ᵐ t ∂volume.restrict (orth Photon), ‖regulatedDensity Reference.values s m r t‖ ≤ Q t := by
    filter_upwards [horth, hbound] with t ht hb
    rw [regulatedDensity, norm_mul, Complex.norm_real, ← hEq t ht]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (norm_setERegulator_le _ _ _ fun i _ => mem_orth.1 ht i)).trans (hb 4 h4)
  refine ⟨fun r => hQ.mono' (hmeas r) (hregBound r), ?_⟩
  have hlimit : limitValue W s = limitValue Reference.values s := integral_congr_ae hae
  rw [hlimit]
  refine tendsto_integral_filter_of_dominated_convergence Q (.of_forall hmeas)
    (.of_forall hregBound) hQ (horth.mono fun t ht => ?_)
  simpa only [regulatedDensity, Function.comp_apply, Complex.ofReal_one, one_mul] using
    ((Complex.continuous_ofReal.tendsto 1).comp
      (tendsto_setERegulator Finset.univ hm fun i _ => mem_orth.1 ht i)).mul_const
        (density Reference.values s 4 t)

/-- **The coefficient of set `s` as a limit in the dimension.** Let the table be the density of the
words `W`, with an integrable bound, and let the density in four dimensions be that of the
reference. Then set `s` has the coefficient `A` exactly if a function that is equal to the value of
the table near four dimensions converges to `A`. -/
theorem ValueTable.Agrees.isGroupVSetCoefficient_iff {W : WordValues} {s : SetIndex} {P :
    ValueTable}
    (hagrees : P.Agrees W s) (hdom : IsDominated W s)
    (hEq : ∀ t ∈ orth Photon, density W s 4 t = density Reference.values s 4 t) {J : ℝ → ℂ}
    (hJ : J =ᶠ[toFour] P.sum) (A : ℝ) :
    IsGroupVSetCoefficient s A ↔ Tendsto J toFour (𝓝 (A : ℂ)) := by
  have hP : Tendsto P.sum toFour (𝓝 (limitValue W s)) := by
    refine ((hagrees.tendsto_sum hdom).comp tendsto_epsilon).congr (fun d => ?_)
    change P.sum (4 - 2 * (((4 - d) / 2 : ℝ) : ℂ)).re = P.sum d
    congr 1
    simp [Complex.sub_re, Complex.mul_re]
    ring
  have hJlim := hP.congr' hJ.symm
  constructor
  · intro hA
    have heq := tendsto_nhds_unique (reference_cutoffs hdom hEq one_pos).2 (hA 1 one_pos).2
    simpa only [heq] using hJlim
  · intro hA m hm
    have heq := tendsto_nhds_unique hJlim hA
    obtain ⟨hint, hlim⟩ := reference_cutoffs hdom hEq hm
    exact ⟨fun r _ _ => hint r, heq ▸ hlim⟩

end

end QED.FourLoop.GroupV

end
