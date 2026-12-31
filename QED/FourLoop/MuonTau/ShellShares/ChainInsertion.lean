module

public import QED.FourLoop.MuonTau.ShellShares.Affine
public import QED.GradedProof.LeptonFamilies.LeptonSplit

/-! The continued chain of two subtracted one-loop polarizations. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex MeasureTheory
open scoped Classical

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own sorted mass_sorted coeff_sorted)
open Shares
open ChainPilot.Marked.Coil.Panel.Photon (alpha transform_real)
open ChainPilot.Same.Folded (profileAt)
open ChainPilot.Marked.Coil.Panel.Ports.Single (units)
open TwoLoop.UnitVPLink (photonD)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

theorem Physical.own_physical (hp : Physical P H) (b : Option (Fin n)) :
    ChainPilot.KS.Physical (own P H b) := by
  cases b with
  | none => exact ⟨⟨hp.he, hp.hm, hp.photon, hp.photon.trans hp.ordered,
      hp.electron.first, hp.electron.second, hp.electron.charge, hp.electron.mass⟩, hp.ordered, hp.small⟩
  | some i =>
    have hm := hp.hm.trans (hp.heavy i)
    have h := hp.pairs i
    exact ⟨⟨hp.he, hm, hp.photon, hp.photon.trans hp.ordered,
      h.first, h.second, h.charge, h.mass⟩, hp.ordered, by
        change P.mγ < 2 * (H i).m
        linarith [hp.small, hp.heavy i]⟩

/-- The sum of the continued bubbles of all regulator blocks. -/
def continuedP (P : Params) (H : Fin n → HeavyLepton) (z : ℂ) : ℂ :=
  ∑ b : Option (Fin n), unit (own P H b) z

/-- On the positive real axis the continuation gives the prescribed signed sum. -/
theorem continuedP_real (hp : Physical P H) {K : ℝ} (hK : 0 ≤ K) :
    continuedP P H K = alpha P * (regulatedP P H K : ℂ) := by
  have hblock (b : Option (Fin n)) :
      unit (own P H b) K = alpha P * (∑ f : OrderNine.Fields,
        (OrderNine.flavors (own P H b)).coeff f *
          ThreeLoop.piHatTwo (K / (OrderNine.flavors (own P H b)).mass f ^ 2) : ℝ) := by
    let Q := own P H b
    have hq := (hp.own_physical b).toRegulated
    have hm : Q.m ≠ 0 := hq.hm.ne'
    have h₁ : Q.M₁ ≠ 0 := (hq.hm.trans hq.h₁).ne'
    have h₂ : Q.M₂ ≠ 0 := (hq.hm.trans hq.h₂).ne'
    have he : alpha Q = alpha P := by cases b <;> rfl
    change unit Q K = _
    rw [unit, he, show (K : ℂ) / (Q.m : ℂ) ^ 2 = ((K / Q.m ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      QFT.Fold.Extension.one_real, transform_real hq (div_nonneg hK (sq_nonneg _))]
    congr 1
    rw [Complex.ofReal_inj]
    rw [Fintype.sum_sum_type, Fin.sum_univ_three]
    simp only [OrderNine.flavors, leptonFlavors, Params.loopCoeff, Params.mass]
    have hdiv (M : ℝ) (hM : M ≠ 0) : K / Q.m ^ 2 / (M ^ 2 / Q.m ^ 2) = K / M ^ 2 := by
      field_simp
    rw [hdiv _ h₁, hdiv _ h₂]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_zero, add_zero]
    change Chain.piHat (K / Q.m ^ 2) + (Q.c₁ * Chain.piHat (K / Q.M₁ ^ 2) +
      Q.c₂ * Chain.piHat (K / Q.M₂ ^ 2)) =
      1 * Chain.piHat (K / Q.m ^ 2) + Q.c₁ * Chain.piHat (K / Q.M₁ ^ 2) +
        Q.c₂ * Chain.piHat (K / Q.M₂ ^ 2)
    ring
  simp only [continuedP, hblock, ← Finset.mul_sum, ← Complex.ofReal_sum, regulatedP]
  congr 2
  rw [← sorted.sum_comp, Fintype.sum_prod_type]
  simp only [mass_sorted, coeff_sorted]

theorem continuedP_low (hp : Physical P H) :
    AnalyticOnNhd ℂ (continuedP P H) cone ∧
      ∃ B ≥ 0, ∀ z ∈ cone, ‖continuedP P H z‖ ≤ B * (1 + ‖z‖) := by
  have h (b : Option (Fin n)) := unit_low (hp.own_physical b).toRegulated
  choose B hB hb using fun b => (h b).2
  constructor
  · intro z hz
    unfold continuedP
    simpa only [Finset.sum_fn] using Finset.univ.analyticAt_sum (fun b _ => (h b).1 z hz)
  · refine ⟨∑ b, B b, Finset.sum_nonneg fun b _ => hB b, fun z hz => ?_⟩
    rw [continuedP, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hb b z hz)

/-- The insertion for two independently summed bubbles. -/
def continuedChain (P : Params) (H : Fin n → HeavyLepton) (z : ℂ) : ℂ :=
  continuedP P H z ^ 2 * light P z ^ 3 * z

theorem continuedChain_tame (hp : Physical P H) : Tame (continuedChain P H) := by
  obtain ⟨hl, C, hC, hc⟩ := light_low (hp.own_physical none).toRegulated
  obtain ⟨hu, B, hB, hb⟩ := continuedP_low hp
  refine ⟨((hu.pow 2).mul (hl.pow 3)).mul analyticOnNhd_id, B ^ 2 * C ^ 3, by positivity,
    fun z hz => ?_⟩
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2
  have h₂ := pow_le_pow_left₀ (by positivity) (hc z hz) 3
  have h₃ := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (le_add_of_nonneg_left zero_le_one : ‖z‖ ≤ 1 + ‖z‖) (norm_nonneg z) (by positivity)
  have hz₀ : 0 < 1 + ‖z‖ := by positivity
  refine le_of_mul_le_mul_right ?_ (pow_pos hz₀ 3)
  rw [continuedChain, norm_mul, norm_mul, norm_pow, norm_pow]
  calc _ = ‖continuedP P H z‖ ^ 2 * (‖light P z‖ * (1 + ‖z‖) ^ 2) ^ 3 * ‖z‖ := by ring
    _ ≤ _ := h₃
    _ = _ := by ring

theorem continuedChain_real (hp : Physical P H) {K : ℝ} (hK : 0 < K) :
    (K : ℂ) * continuedChain P H K = (((units P)⁻¹ * MuonTau.lineC P H K : ℝ) : ℂ) := by
  rw [continuedChain, continuedP_real hp hK.le, light_real, MuonTau.lineC, alpha, units, inv_div]
  push_cast
  ring

/-- Integrability of the photon line with the full ordered-pair sum. -/
theorem lineC_integrable (hp : Physical P H) : IntegrableOn (MuonTau.lineC P H) (Set.Ioi 0) :=
  tame_int (continuedChain_tame hp) (inv_ne_zero (units_ne (hp.own_physical none).toRegulated))
    (fun _ hK => continuedChain_real hp hK)

end
end QED.FourLoop.MuonTau

end
