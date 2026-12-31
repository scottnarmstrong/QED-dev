module

public import QED.FourLoop.MuonTau.Links
public import QED.FourLoop.SetOne.WordKernels
public import QED.ChainProof.HCValueLink
import QED.Chain.HeavyVPOuter

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped Real
open Filter Topology MeasureTheory Set
open QED.WickModel (Params)
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.ChainProof QED.ChainProof.HCValue
open QED.TwoLoop.UnitVPLink (photonD photonVar specJ)
open QED.Chain.ChainB

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}

/-- The marked photon after three subtracted one-loop insertions, with their charge factors removed. -/
def iaKernel (P : Params) (H : Fin n → HeavyLepton) (s : ℝ) : ℝ :=
  photonD P.mγ P.Λ s * (s * photonD P.mγ P.Λ s * regulatedP P H s) ^ 3

/-- Every copy has mass at least the mass of the external electron. -/
theorem Fermions.mass_ge (hp : Fermions P H) (f : Flavour n) :
    P.m ≤ (leptonFlavors P H).mass f := by
  rcases f with f | ⟨i, f⟩
  · fin_cases f
    · exact le_rfl
    · exact hp.electron.first.le
    · exact hp.electron.second.le
  · fin_cases f
    · exact (hp.heavy i).le
    · exact (hp.heavy i).le.trans (hp.pairs i).first.le
    · exact (hp.heavy i).le.trans (hp.pairs i).second.le

/-- One-loop scalar in mass-normalized variables. -/
theorem specJ_mass_eq {M s : ℝ} (hM : M ≠ 0) (hs : 0 ≤ s) :
    specJ M s = ThreeLoop.piHatTwo (s / M ^ 2) := by
  have h := specJ_mul_sq (m := M) hM M (s / M ^ 2)
  rw [show M ^ 2 * (s / M ^ 2) = s by field_simp, div_self hM,
    specJ_one_eq_piHat (by linarith [div_nonneg hs (sq_nonneg M)] : -4 < s / M ^ 2)] at h
  exact h

/-- Spacelike continuity, inherited from the individual subtracted spectral bubbles. -/
theorem regulatedP_continuous (hp : Fermions P H) : ContinuousOn (regulatedP P H) (Ioi 0) := by
  intro s hs
  have hM (f : Flavour n) : (leptonFlavors P H).mass f ≠ 0 :=
    (hp.hm.trans_le (hp.mass_ge f)).ne'
  refine ((continuousOn_finsetSum _ fun f _ =>
    (continuousOn_const.mul (continuousOn_specJ (hM f)))) :
    ContinuousOn (fun s => ∑ f, (leptonFlavors P H).coeff f * specJ ((leptonFlavors P H).mass f) s) (Ioi 0)) |>.congr ?_ s hs
  intro t ht
  simp only [regulatedP, specJ_mass_eq (hM _) (le_of_lt ht)]

/-- The continuous real scalar grows at most linearly. -/
theorem regulatedP_bound (hp : Fermions P H) {s : ℝ} (hs : 0 ≤ s) :
    |regulatedP P H s| ≤
      (∑ f, |(leptonFlavors P H).coeff f| / (15 * (leptonFlavors P H).mass f ^ 2)) * s := by
  unfold regulatedP
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ => ?_
  have hm := hp.hm.trans_le (hp.mass_ge f)
  rw [← specJ_mass_eq hm.ne' hs, abs_mul, abs_of_nonneg (specJ_nonneg hm.ne' hs)]
  exact (mul_le_mul_of_nonneg_left (specJ_le_div hm.ne' hs) (abs_nonneg _)).trans_eq (by ring)

/-- The four photon propagators compensate the growth of the three insertions. -/
theorem iaKernel_bound (hp : Physical P H) : ∃ C : ℝ, ∀ s, 0 ≤ s → |iaKernel P H s| ≤ C := by
  let A := ∑ f, |(leptonFlavors P H).coeff f| / (15 * (leptonFlavors P H).mass f ^ 2)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨(A * P.Λ ^ 2) ^ 3 * (1 / P.mγ ^ 2), fun s hs => ?_⟩
  have hγ := hp.photon
  have hΛ := hp.photon.trans hp.ordered
  have hD := photonD_nonneg hγ hp.ordered.le hs
  have hle : photonD P.mγ P.Λ s ≤ 1 / P.mγ ^ 2 := by
    unfold photonD
    exact (sub_le_self _ (by positivity)).trans (one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_left hs))
  have hd : s ^ 2 * photonD P.mγ P.Λ s ≤ P.Λ ^ 2 := by
    have e : photonD P.mγ P.Λ s =
        (P.Λ ^ 2 - P.mγ ^ 2) / ((s + P.mγ ^ 2) * (s + P.Λ ^ 2)) := by
      unfold photonD
      field_simp
      ring
    rw [e, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hs (sq_nonneg P.Λ)) (sq_nonneg P.Λ),
      mul_nonneg (mul_nonneg hs (sq_nonneg P.mγ)) (sq_nonneg P.Λ),
      mul_nonneg (sq_nonneg P.mγ) (mul_nonneg (sq_nonneg P.Λ) (sq_nonneg P.Λ)),
      mul_nonneg (sq_nonneg s) (sq_nonneg P.mγ)]
  have hb : |s * photonD P.mγ P.Λ s * regulatedP P H s| ≤ A * P.Λ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hs hD)]
    calc
      _ ≤ s * photonD P.mγ P.Λ s * (A * s) :=
        mul_le_mul_of_nonneg_left (regulatedP_bound hp.toFermions hs) (mul_nonneg hs hD)
      _ = A * (s ^ 2 * photonD P.mγ P.Λ s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hA
  rw [iaKernel, abs_mul, abs_of_nonneg hD, abs_pow, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb 3) hle hD (by positivity)

/-- The scalar functional is continuous at zero transfer from the right. -/
theorem iaKernel_limit (hp : Physical P H) :
    Tendsto (fun q => outerAt P.m q (iaKernel P H)) (𝓝[>] 0)
      (𝓝 (outerAt P.m 0 (iaKernel P H))) := by
  obtain ⟨C, hc⟩ := iaKernel_bound hp
  have hm : Measurable (regulatedP P H) := by
    unfold regulatedP
    exact Finset.measurable_sum _ fun f _ =>
      measurable_const.mul (QED.Chain.ChainB.measurable_piHat.comp (measurable_id.div_const _))
  have hD := measurable_photonD P.mγ P.Λ
  refine tendsto_outerAt hp.hm (hD.mul (((measurable_id.mul hD).mul hm).pow_const 3)) ?_ hc
  have hD : ContinuousOn (photonD P.mγ P.Λ) (Ioi 0) := by
    intro s hs
    have hγ := hp.photon
    have hΛ := hp.photon.trans hp.ordered
    have hs' : 0 < s := hs
    unfold photonD
    have h1 : s + P.mγ ^ 2 ≠ 0 := by positivity
    have h2 : s + P.Λ ^ 2 ≠ 0 := by positivity
    exact ((continuousAt_const.div (continuousAt_id.add continuousAt_const) h1).sub
      (continuousAt_const.div (continuousAt_id.add continuousAt_const) h2)).continuousWithinAt
  exact hD.mul (((continuousOn_id.mul hD).mul (regulatedP_continuous hp.toFermions)).pow 3)

/-- Evaluation of the normalized scalar functional at zero transfer. -/
theorem iaKernel_zero (P : Params) (H : Fin n → HeavyLepton) :
    4 * π ^ 2 * outerAt P.m 0 (iaKernel P H) = Family.Ia.fixed P H := by
  rw [outerAt_zero]
  have hπ := Real.pi_ne_zero
  have e : 4 * π ^ 2 * (P.m ^ 2 * (1 / (4 * π ^ 2) *
      ∫ y in (0 : ℝ)..1, y ^ 2 * iaKernel P H (P.m ^ 2 * photonVar y))) =
      P.m ^ 2 * (∫ y in (0 : ℝ)..1, y ^ 2 * iaKernel P H (P.m ^ 2 * photonVar y)) := by
    field_simp
  rw [e, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  simp only [iaKernel, photonVar]
  by_cases hx1 : x = 1
  · subst x
    simp
  · field_simp

end QED.FourLoop.MuonTau
end
end
