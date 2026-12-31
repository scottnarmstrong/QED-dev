module

public import QED.FourLoop.MuonTau.Algebra
public import QED.FourLoop.MuonTau.Regulators
public import QED.ChainProof.SetAKSKSSpec
import QED.Chain.VPChainPiHat
import Mathlib.Tactic.Linarith

/-! Dispersion at fixed fermion masses. Each regulator copy shares the mass
counterterm of its own physical lepton, including in the logarithm. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace QED.FourLoop.MuonTau

open WickModel (Params)
open Lepton (HeavyLepton)
open ChainProof.SetAKS (ksSpecKer ksSpecRho ksDm ksS_piHat4_sub_ksDm_eq)
open ThreeLoop (piHatTwo piHatFour)

variable {n : ℕ}

/-- Electron block in the same coordinates as a heavy block. -/
def electron (P : Params) : HeavyLepton := ⟨P.m, P.M₁, P.M₂, P.c₁, P.c₂⟩

/-- A function of physical mass, loop mass and squared momentum. -/
abbrev Insertion := ℝ → ℝ → ℝ → ℝ

/-- One physical loop and its two regulator copies. -/
def block (f : Insertion) (h : HeavyLepton) (K : ℝ) : ℝ :=
  f h.m h.m K + (h.c₁ * f h.m h.M₁ K + h.c₂ * f h.m h.M₂ K)

/-- The momentum is in units of the electron mass before the insertions are evaluated. -/
def total (f : Insertion) (P : Params) (H : Fin n → HeavyLepton) (x : ℝ) : ℝ :=
  let K := P.m ^ 2 * (x ^ 2 / (1 - x))
  block f (electron P) K + ∑ i, block f (H i) K

/-- The one-loop spectral integral for a single copy. -/
def spectrumP (_μ M K : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, v ^ 2 * (1 - v ^ 2 / 3) / (1 - v ^ 2) *
    ((K / M ^ 2) / (K / M ^ 2 + 4 / (1 - v ^ 2)))

/-- The two-loop spectral integral, with the mass subtraction in its density. -/
def spectrumQ (μ M K : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, ksSpecKer (K / M ^ 2) v * ksSpecRho (Real.log (M ^ 2 / μ ^ 2)) v

def spaceP (_μ M K : ℝ) : ℝ := piHatTwo (K / M ^ 2)

def spaceQ (μ M K : ℝ) : ℝ :=
  piHatFour (K / M ^ 2) - 3 / 4 * Real.log (M ^ 2 / μ ^ 2) * ksDm (K / M ^ 2)

/-- The photon-limit expression, still summed over all regulator copies. -/
def Family.dispersion (G : Family) (P : Params) (H : Fin n → HeavyLepton) : ℝ :=
  ∫ x in (0 : ℝ)..1, G.density x (total spectrumP P H x) (total spectrumQ P H x)

/-- The corresponding real density for removing the fermion regulators. -/
def Family.pvDensity (G : Family) (P : Params) (H : Fin n → HeavyLepton) (x : ℝ) : ℝ :=
  G.density x (total spaceP P H x) (total spaceQ P H x)

theorem spectrumP_eq (μ M : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    spectrumP μ M K = spaceP μ M K :=
  (Chain.piHat_eq_spectral (s := K / M ^ 2)
    (by linarith [div_nonneg hK (sq_nonneg M)])).symm

theorem spectrumQ_eq (μ M : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    spectrumQ μ M K = spaceQ μ M K :=
  (ksS_piHat4_sub_ksDm_eq (σ := K / M ^ 2)
    (by linarith [div_nonneg hK (sq_nonneg M)]) _).symm

theorem spaceQ_self {m : ℝ} (hm : 0 < m) (K : ℝ) :
    spaceQ m m K = piHatFour (K / m ^ 2) := by
  simp [spaceQ, div_self (pow_ne_zero 2 hm.ne')]

/-- The spectral integrals can be replaced before decoupling, with both PV
coefficients still attached to the same block. -/
theorem Family.dispersion_eq (G : Family) (P : Params) (H : Fin n → HeavyLepton) :
    G.dispersion P H = ∫ x in (0 : ℝ)..1, G.pvDensity P H x := by
  unfold dispersion
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hK := mul_nonneg (sq_nonneg P.m) (div_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2))
  simp only [pvDensity, total, block, spectrumP_eq _ _ hK, spectrumQ_eq _ _ hK]

/-- The contribution of the physical copy in each block, in ratio coordinates. -/
theorem physical_copies {P : Params} (hm : 0 < P.m) (mH : Fin n → ℝ)
    (hh : ∀ i, P.m < mH i) (x : ℝ) :
    let K := P.m ^ 2 * (x ^ 2 / (1 - x))
    let y := fun i => P.m / mH i
    (spaceP P.m P.m K + ∑ i, spaceP (mH i) (mH i) K) = sumP y x ∧
    (spaceQ P.m P.m K + ∑ i, spaceQ (mH i) (mH i) K) = sumQ y x := by
  have h (M : ℝ) : P.m ^ 2 * (x ^ 2 / (1 - x)) / M ^ 2 =
      (P.m / M) ^ 2 * (x ^ 2 / (1 - x)) := by rw [div_pow, div_mul_eq_mul_div]
  simp only [sumP, sumQ, bubble, polarization, spaceQ_self hm, fun i => spaceQ_self (hm.trans (hh i)),
    spaceP, h, div_self hm.ne', and_self]

end QED.FourLoop.MuonTau

end

end
