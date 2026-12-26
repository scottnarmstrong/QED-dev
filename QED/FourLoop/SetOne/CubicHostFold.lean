/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicHost
public import QED.FourLoop.SetOne.CubicResult
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Use the continuous one-insertion response at both regulator masses
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open QED.Chain QED.ChainPilot.Same QED.ChainPilot.Same.Folded
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine
open QFT.Corner (J Has inside square prod_mem reparam)
open QFT.Fold
open Sample

def response (P : Params) (p q T : ℝ) :=
  extra ((p/P.m)^2) ((q/P.m)^2) T (host P p q)
def superposition (P X : Params) :=
  applyTo (profileAt X) (factor (response P X.mγ X.Λ))
def prediction (P X : Params) := ∫ u, superposition P X u ∂ν

variable {P X : Params} {η : ℝ}

theorem response_ae (he : P.e ≠ 0) (hm : 0 < P.m) {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    kernel P p q =ᵐ[volume.restrict (Ici 4)] response P p q := by
  filter_upwards [ae_restrict_mem measurableSet_Ici,ae_ne_heavy_spectral_mass P.m p,
    ae_ne_heavy_spectral_mass P.m q] with T hT hA hB
  exact pullback he hm hp hpq (lt_of_lt_of_le (by norm_num) hT) hA.symm hB.symm

theorem folded_ae (he : P.e ≠ 0) (hm : 0 < P.m) (hp : 0 < X.mγ) (hpq : X.mγ < X.Λ) :
    effective P X =ᵐ[ν] superposition P X := by
  have h := pull_null (P := fun T => kernel P X.mγ X.Λ T = response P X.mγ X.Λ T)
    (response_ae he hm hp hpq)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with u hu
  exact congrArg (fun y => weight (profileAt X) u * (y/u.1^2)) hu

theorem ordered_masses (P : Params) : Cutoffs P (fun X => 0 < X.mγ ∧ X.mγ < X.Λ) := by
  exact ⟨0,fun _ _ _ _ _ _ _ _ _ _ => ⟨1,one_pos,1,fun _ _ h _ a b => ⟨h,a.trans b⟩⟩⟩

theorem predicted (he : P.e ≠ 0) (hm : 0 < P.m) (hη : 0 < η) :
    Cutoffs P fun X => Integrable (superposition P X) ν ∧
      readout P X = prediction P X ∧ |prediction P X - Same.value| < η := by
  apply Cutoffs.zip (ordered he hm hη) (ordered_masses P)
  intro X _ _ h k
  have hX := folded_ae he hm k.1 k.2
  have e : readout P X = prediction P X := integral_congr_ae hX
  exact ⟨h.1.congr hX,e,e ▸ h.2⟩

def Check (Y : Amplitude) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → ∀ η : ℝ, 0 < η →
    Small P (fun X D p' p => Estimate Y (prediction P X) η X D p' p)

theorem check_iff {Y : Amplitude} : Check Y ↔ Same.Comparison Y := by
  rw [← equivalent]
  constructor
  · intro h P he hm η hη
    apply Cutoffs.zip (predicted he hm hη) (h P he hm η hη)
    intro X _ _ hx hg
    simp only [hx.2.1]
    exact hg
  intro h P he hm η hη
  apply Cutoffs.zip (predicted he hm hη) (h P he hm η hη)
  intro X _ _ hx hg
  simp only [← hx.2.1]
  exact hg

theorem physical_of_check {Y : Amplitude} (h : Check Y) : Block Y Same.value :=
  block_of_comparison (check_iff.mp h)

end
end QED.ChainPilot.Cubic
end
