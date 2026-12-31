module

public import QED.FourLoop.MuonTau.ShellShares.PairBlocks
public import QED.FourLoop.SetTwo.RayErrorPhysical

/-! The continued fourth-order polarization after summation over physical
lepton blocks. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Complex MeasureTheory
open scoped Classical

namespace QED.FourLoop.MuonTau

open Graded (leptonRep)
open GradedProof.RPi4
open Lepton (HeavyLepton leptonFlavors)
open LeptonFamilies (own)
open WickModel (Params)
open Shares
open ChainPilot.Marked.Coil.Panel.Ports.Single (units Valid exists_valid)
open ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (form_pair subQ)
open ChainProof.SetANestedAt (setAR)
open TwoLoop.UnitVPLink (photonD)

noncomputable section

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- Each term of this finite sum is a complete fourth-order polarization block. -/
def continuedTwoLoop (P : Params) (H : Fin n → HeavyLepton)
    (f : Option (Fin n) → ℂ → ℂ) (z : ℂ) : ℂ := ∑ b, insertA (own P H b) (f b) z

theorem continuedTwoLoop_tame (hp : Physical P H) {f : Option (Fin n) → ℂ → ℂ}
    (hf : ∀ b, Valid (own P H b) (f b)) : Tame (continuedTwoLoop P H f) := by
  have h (b : Option (Fin n)) := tameA (hp.own_physical b).toRegulated (hf b)
  choose B hB hb using fun b => (h b).bound
  refine ⟨?_, ∑ b, B b, Finset.sum_nonneg fun b _ => hB b, ?_⟩
  · intro z hz
    unfold continuedTwoLoop
    simpa only [Finset.sum_fn] using Finset.univ.analyticAt_sum (fun b _ => (h b).analytic z hz)
  · intro z hz
    rw [continuedTwoLoop]
    calc _ ≤ (∑ b, ‖insertA (own P H b) (f b) z‖) * (1 + ‖z‖) ^ 3 :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ b, B b := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun b _ => hb b z hz

theorem continuedTwoLoop_real (hp : Physical P H) {f : Option (Fin n) → ℂ → ℂ}
    (hf : ∀ b, Valid (own P H b) (f b)) {K : ℝ} (hK : 0 < K) :
    (K : ℂ) * continuedTwoLoop P H f K = (((units P)⁻¹ * MuonTau.lineA P H K : ℝ) : ℂ) := by
  have hb (b : Option (Fin n)) :
      (K : ℂ) * insertA (own P H b) (f b) K =
        ((((qPair (OrderNine.flavors (own P H b)) leptonRep P.e P.mγ P.Λ K -
          qPair (OrderNine.flavors (own P H b)) leptonRep P.e P.mγ P.Λ 0).re * K *
          photonD P.mγ P.Λ K ^ 2 : ℝ)) : ℂ) := by
    let Q := own P H b
    have hq := hp.own_physical b
    have hne := units_ne hq.toRegulated
    rw [realA hq (hf b) K hK, ChainPilot.Marked.Coil.Panel.Ports.Single.line, inv_mul_cancel_left₀ hne,
      setAR, ite_eq_left hK, form_pair hq hK.le, subQ]
    cases b <;> rfl
  have h0 : -(4 * P.m ^ 2) < (0 : ℝ) := by nlinarith [hp.hm]
  have h1 := h0.trans hK
  rw [continuedTwoLoop, Finset.mul_sum, MuonTau.lineA, ite_eq_left hK, regulatedQ, ← units,
    qPair_blocks hp h1, qPair_blocks hp h0, ← Finset.sum_sub_distrib]
  have hu : units P ≠ 0 := units_ne (hp.own_physical none).toRegulated
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_left₀ hu]
  simp only [hb, Complex.re_sum, Finset.sum_mul, Complex.ofReal_sum]

/-- A tame continuation exists for the complete fourth-order line. -/
theorem exists_continuedTwoLoop (hp : Physical P H) :
    ∃ f : Option (Fin n) → ℂ → ℂ, (∀ b, Valid (own P H b) (f b)) ∧
      Tame (continuedTwoLoop P H f) ∧
      ∀ K : ℝ, 0 < K → (K : ℂ) * continuedTwoLoop P H f K =
        (((units P)⁻¹ * MuonTau.lineA P H K : ℝ) : ℂ) := by
  choose f hf using fun b => exists_valid (hp.own_physical b)
  exact ⟨f, hf, continuedTwoLoop_tame hp hf, fun _ hK => continuedTwoLoop_real hp hf hK⟩

theorem lineA_integrable (hp : Physical P H) : IntegrableOn (MuonTau.lineA P H) (Set.Ioi 0) := by
  obtain ⟨f, _, ht, hr⟩ := exists_continuedTwoLoop hp
  exact tame_int ht (inv_ne_zero (units_ne (hp.own_physical none).toRegulated)) hr

end
end QED.FourLoop.MuonTau

end
