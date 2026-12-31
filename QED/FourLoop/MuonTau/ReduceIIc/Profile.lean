module

public import QED.FourLoop.MuonTau.Links
public import QED.FourLoop.SetTwo.SpectraBound
public import QED.FourLoop.Shares.PortionC

/-! The signed spectral profile of all closed fermion flavours. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.ChainPilot.Same.Folded (profile slow mass)
open QFT.Fold QFT.Corner
open QED.ChainPilot.Marked.Coil.Panel.Photon (profile_delta frac_cancel)
open QED.GradedProof.RPi4
open QED.TwoLoop.UnitVPLink (photonD)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Balance (triple)

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- Spectral mass ratios use the open electron mass for every closed flavour. -/
def massRatio (P : Params) (H : Fin n → HeavyLepton) (f : Flavour n) : ℝ :=
  (leptonFlavors P H).mass f ^ 2 / P.m ^ 2

/-- The signed density, including the regulator copies of every physical species. -/
def chainProfile (P : Params) (H : Fin n → HeavyLepton) (r : ℝ) : ℝ :=
  ∑ f, (leptonFlavors P H).coeff f * profile (massRatio P H f) r

def profileAmount (P : Params) (H : Fin n → HeavyLepton) : ℝ :=
  ∑ f, |(leptonFlavors P H).coeff f|

def profileEndpoint (P : Params) (H : Fin n → HeavyLepton) : ℝ :=
  ∑ f, |(leptonFlavors P H).coeff f| * massRatio P H f

theorem Fermions.massRatio_ge (hf : Fermions P H) (f : Flavour n) : 1 ≤ massRatio P H f := by
  have hm := le_leptonFlavors_mass P H hf.electron.first hf.electron.second hf.heavy
    (fun i => (hf.pairs i).first) (fun i => (hf.pairs i).second) f
  exact (one_le_div (sq_pos_of_pos hf.hm)).mpr (pow_le_pow_left₀ hf.hm.le hm 2)

/-- The fold estimates apply to the finite sum with the sum of absolute weights. -/
theorem Fermions.chainProfile_suitable (hf : Fermions P H) :
    Suitable (chainProfile P H) (profileAmount P H) := by
  classical
  have hs (s : Finset (Flavour n)) : Suitable
      (fun r => ∑ f ∈ s, (leptonFlavors P H).coeff f * profile (massRatio P H f) r)
      (∑ f ∈ s, |(leptonFlavors P H).coeff f|) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨le_rfl, measurable_const, fun _ _ => rfl, fun _ _ => by simp,
        fun _ _ _ _ => by simp⟩
    | insert f s hfs ih =>
      simpa only [Finset.sum_insert hfs, mul_one] using
        ((ChainPilot.Same.Folded.profile_suitable (hf.massRatio_ge f)).mul
          ((leptonFlavors P H).coeff f)).add ih
  exact hs Finset.univ

/-- The total charge cancellation removes the constant high-mass endpoint. -/
theorem Fermions.chainProfile_fourth (hf : Fermions P H) (r : ℝ) :
    |chainProfile P H r| ≤ profileEndpoint P H * r ^ 4 := by
  have hz := leptonFlavors_sum_coeff P H hf.electron.charge (fun i => (hf.pairs i).charge)
  have h : chainProfile P H r = ∑ f, (leptonFlavors P H).coeff f *
      (profile (massRatio P H f) r - slow 1) := by
    simp only [chainProfile, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  rw [h, profileEndpoint, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (profile_delta (zero_le_one.trans (hf.massRatio_ge f)) r) (abs_nonneg _)

/-- The real Stieltjes transform gives the normalized subtracted bubble sum. -/
theorem Fermions.chainProfile_transform (hf : Fermions P H) {K : ℝ} (hK : 0 ≤ K) :
    transform (chainProfile P H) (K / P.m ^ 2) = regulatedP P H K := by
  let q := K / P.m ^ 2
  have hq : 0 ≤ q := div_nonneg hK (sq_nonneg _)
  have hi (f : Flavour n) := (ChainPilot.Same.Folded.bubble_has (hf.massRatio_ge f) hq).mul
    ((leptonFlavors P H).coeff f)
  have he (r : ℝ) : integrand (chainProfile P H) q r =
      ∑ f, (leptonFlavors P H).coeff f * integrand (profile (massRatio P H f)) q r := by
    unfold chainProfile integrand
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  change (∫ r, integrand (chainProfile P H) q r ∂μ) = _
  simp only [he]
  change (∫ r, ∑ f, (leptonFlavors P H).coeff f * integrand (profile (massRatio P H f)) q r ∂ChainPilot.Same.μ) = _
  rw [integral_finsetSum Finset.univ (fun f _ => (hi f).1)]
  unfold regulatedP
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [(hi f).2]
  congr 1
  rw [show q / massRatio P H f = K / (leptonFlavors P H).mass f ^ 2 by
    unfold q massRatio; rw [div_div_div_cancel_right₀ (pow_ne_zero _ hf.hm.ne')]]
  rfl

/-- The two insertions are represented by the square of a single signed transform. -/
theorem Fermions.chainProfile_square (hf : Fermions P H) {K : ℝ} (hK : 0 ≤ K) :
    Integrable (applyTo (chainProfile P H) (QFT.Fold.resolvent (K / P.m ^ 2))) square ∧
    fold (chainProfile P H) (QFT.Fold.resolvent (K / P.m ^ 2)) = regulatedP P H K ^ 2 := by
  rw [← hf.chainProfile_transform hK]
  exact square_formula hf.chainProfile_suitable (by positivity)

/-- Remove the inverse square of the folded spectral coordinate from the weight. -/
def chainWeight (P : Params) (H : Fin n → HeavyLepton) (v : ℝ × ℝ) : ℝ :=
  weight (chainProfile P H) v / v.1 ^ 2

/-- The folded weight is measurable. -/
theorem Fermions.chainWeight_measurable (hf : Fermions P H) : Measurable (chainWeight P H) :=
  (weight_meas hf.chainProfile_suitable).div (measurable_fst.pow_const _)

/-- Absolute weight remains integrable after extracting the inverse spectral coordinate. -/
theorem Fermions.chainWeight_integrable (hf : Fermions P H) : Integrable (chainWeight P H) square := by
  let A := profileAmount P H
  let B := profileEndpoint P H
  have hA : 0 ≤ A := hf.chainProfile_suitable.positive
  have hB : 0 ≤ B := Finset.sum_nonneg fun f _ =>
    mul_nonneg (abs_nonneg _) (zero_le_one.trans (hf.massRatio_ge f))
  have hi := (QFT.Corner.one_has.prod QFT.Fold.sqrt_moment).mul (64 * B * A)
  refine hi.1.mono' hf.chainWeight_measurable.aestronglyMeasurable ?_
  filter_upwards [QFT.Corner.both] with v hv
  have hx := hv.1.1
  have ht := hv.2.1
  have hg := QFT.Fold.gaps hv.2
  have hh := hg.1.trans_le hg.2.1
  have hw := flux_bound hf.chainProfile_suitable (div_pos hx ht) hv.2
  have hb : |chainProfile P H v.1| ≤ B * v.1 ^ 2 :=
    (hf.chainProfile_fourth v.1).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le hv.1.2.le (by decide : 2 ≤ 4)) hB)
  rw [Real.norm_eq_abs]
  change |32 * chainProfile P H v.1 * flux (chainProfile P H) (v.1 / v.2) v.2 /
    (1 - v.2 ^ 4) / v.1 ^ 2| ≤ 64 * B * A * (1 * (1 / Real.sqrt (1 - v.2)))
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hh, abs_of_pos (sq_pos_of_pos hx),
    abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  refine le_trans (b := 64 * B * A / Real.sqrt (1 - v.2 ^ 4)) ?_ ?_
  · refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 32))
        hw (abs_nonneg _) (by positivity)) hh.le) (sq_nonneg _)).trans ?_
    change 32 * (B * v.1 ^ 2) * (2 * A * Real.sqrt (1 - v.2 ^ 4)) / _ / _ ≤ _
    field_simp
    rw [Real.sq_sqrt hh.le]
    exact le_of_eq (by ring)
  · rw [one_mul, mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hg.1)
      (Real.sqrt_le_sqrt hg.2.1)

/-- The folded line identity holds pointwise for positive squared momentum. -/
theorem Physical.chainLine_at_mass (hp : Physical P H) {K : ℝ} (hK : 0 < K)
    {v : ℝ × ℝ} (hv : v.1 ∈ J) :
    chainWeight P H v * triple P (ChainPilot.Same.Folded.mass v.1) K =
      K ^ 2 * photonD P.mγ P.Λ K ^ 3 *
        applyTo (chainProfile P H) (QFT.Fold.resolvent (K / P.m ^ 2)) v := by
  have hm := hp.hm
  have hγ := hp.photon
  have hΛ := hp.photon.trans hp.ordered
  have hx := hv.1
  have hb : 0 ≤ P.Λ ^ 2 - P.mγ ^ 2 := by nlinarith [hp.ordered]
  have hD : photonD P.mγ P.Λ K = (P.Λ ^ 2 - P.mγ ^ 2) /
      ((K + P.mγ ^ 2) * (K + P.Λ ^ 2)) := by
    rw [photonD]
    field_simp
    ring
  rw [chainWeight, ChainPilot.Marked.Coil.Panel.Ports.Balance.triple,
    ChainPilot.Cubic.line3, applyTo, QFT.Fold.resolvent, hD, ChainPilot.Same.Folded.mass, abs_of_nonneg hb]
  field_simp

/-- The folded spectral value is the fixed-regulator line of group II(c). -/
theorem Physical.chainLine_spectral (hp : Physical P H) {K : ℝ} (hK : 0 < K) :
    ∫ v, chainWeight P H v * triple P (ChainPilot.Same.Folded.mass v.1) K ∂square = lineC P H K := by
  rw [integral_congr_ae (g := fun v => K ^ 2 * photonD P.mγ P.Λ K ^ 3 *
    applyTo (chainProfile P H) (QFT.Fold.resolvent (K / P.m ^ 2)) v)
    (QFT.Corner.both.mono fun v hv => hp.chainLine_at_mass hK hv.1), integral_const_mul]
  change _ * fold _ _ = _
  rw [(hp.toFermions.chainProfile_square hK.le).2, lineC]
  ring

end QED.FourLoop.MuonTau

end

end
