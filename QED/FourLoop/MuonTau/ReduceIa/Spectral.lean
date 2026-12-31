module

public import QED.FourLoop.MuonTau.ReduceIa.Blocks
public import QED.FourLoop.SetOne.TripleContract
import QED.WickModel.LszPhotonLeg

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex MeasureTheory QED.WickModel QED.ChainProof QED.ChainProof.HCValue
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.ChainPilot.Spectral QED.ChainPilot.Spectral.Path
open scoped Real

namespace QED.ChainPilot.Spectral

/-- A spectral degree bound persists when the lower mass threshold decreases. -/
theorem Built.lowerMass {m M : ℝ} {d : ℕ} {F : Scalar} (h : Built M d F)
    (hle : m ≤ M) : Built m d F := by
  induction h with
  | base a ha =>
    let b := fun i => (⟨(a i).mass, hle.trans (a i).lower, (a i).w, (a i).cont⟩ : Slot m)
    exact Built.base b ha
  | add _ _ ih ih' => exact ih.add ih'
  | scale hc _ ih => exact ih.scale hc

end QED.ChainPilot.Spectral

namespace QED.FourLoop.MuonTau

variable {n : ℕ} {P : Params} {H : Fin n → HeavyLepton}

/-- Give one block its own photon subtraction for application of the single-block spectral lemmas. -/
def blockShell (P : Params) (H : Fin n → HeavyLepton) (b : Option (Fin n)) : Params :=
  let Q := blockParams P H b
  { Q with δ₃ := vacuumPolarizationLoop Q 0 }

theorem blockShell_mass (hp : Fermions P H) (b : Option (Fin n)) :
    P.m ≤ (blockShell P H b).m := by
  cases b with
  | none => exact le_rfl
  | some i => exact (hp.heavy i).le

/-- Every isolated block satisfies the hypotheses of the one-loop spectral calculation. -/
theorem blockShell_admissible (hp : Physical P H) (b : Option (Fin n)) :
    ChainAdmissible (blockShell P H b) := by
  have hf : Fermions { P with ε := 1 } H :=
    ⟨hp.he, hp.hm, hp.heavy, hp.electron, hp.pairs⟩
  have hb : QED.ChainPilot.Energy.Regular (blockParams { P with ε := 1 } H b) :=
    block_regular (P := { P with ε := 1 }) hf (by norm_num) b
  have he : (blockShell P H b).e = P.e := by cases b <;> rfl
  have hγ : (blockShell P H b).mγ = P.mγ := by cases b <;> rfl
  have hΛ : (blockShell P H b).Λ = P.Λ := by cases b <;> rfl
  have hm : 0 < (blockShell P H b).m := by cases b <;> exact hp.hm.trans_le (blockShell_mass hp.toFermions _)
  have hm₁ : (blockShell P H b).m < (blockShell P H b).M₁ := by cases b <;> exact hb.hm₁
  have hm₂ : (blockShell P H b).m < (blockShell P H b).M₂ := by cases b <;> exact hb.hm₂
  have hPV₁ : 1 + (blockShell P H b).c₁ + (blockShell P H b).c₂ = 0 := by cases b <;> exact hb.pv₁
  have hPV₂ : (blockShell P H b).m ^ 2 + (blockShell P H b).c₁ * (blockShell P H b).M₁ ^ 2 +
      (blockShell P H b).c₂ * (blockShell P H b).M₂ ^ 2 = 0 := by cases b <;> exact hb.pv₂
  refine ⟨hm, by simpa [hγ] using hp.photon, by simpa [hΛ] using hp.photon.trans hp.ordered,
    hm₁, hm₂, hPV₁, hPV₂, he ▸ hp.he, by simpa [hγ,hΛ] using hp.ordered, ?_, ?_⟩
  · rw [hγ]
    linarith [hp.small, blockShell_mass hp.toFermions b]
  · unfold IsPhotonOnShell
    rw [vacuumPolarization_eq_loop]
    have h : (blockShell P H b).δ₃ = vacuumPolarizationLoop (blockShell P H b) 0 := rfl
    rw [h]
    simp

/-- The full flavour spectral functions are finite sums of one-block spectral functions. -/
def sumPolar (hp : Physical P H) : Scalar :=
  fun ε s => ∑ b : Option (Fin n), polar (blockShell_admissible hp b) ε s

def sumRemainder (hp : Physical P H) : Scalar :=
  fun ε s => ∑ b : Option (Fin n), QED.ChainPilot.Spectral.remainder (blockShell_admissible hp b) ε s

theorem built_sumPolar (hp : Physical P H) : Built P.m 1 (sumPolar hp) :=
  Built.sum _ fun b _ => (built_polar (blockShell_admissible hp b)).lowerMass (blockShell_mass hp.toFermions b)

theorem built_sumRemainder (hp : Physical P H) : Built P.m 1 (sumRemainder hp) :=
  Built.sum _ fun b _ => (built_remainder (blockShell_admissible hp b)).lowerMass
    (blockShell_mass hp.toFermions b)

theorem sumPolar_zero (hp : Physical P H) {s : ℝ} (hs : 0 ≤ s) :
    sumPolar hp 0 s =
      (∑ b : Option (Fin n), vacuumPolarizationLoop (blockParams P H b) s : ℝ) := by
  simp only [sumPolar, polar_zero _ hs, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun b _ => rfl

end QED.FourLoop.MuonTau
end
end
