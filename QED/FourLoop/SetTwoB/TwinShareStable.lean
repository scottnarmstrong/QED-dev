/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinShareLinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Moving a spectral mass inside all four local integrals
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Share
noncomputable section

variable {a b C T s t p q x y : ℝ} {R : ℝ → ℝ} {P : Params}

open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitSCLimit QED.TwoLoop.UnitSCClose
open QED.ChainPilot.Centered (val massVal)
variable {U A B X : ℝ}

open QED.ChainPilot.Marked.Coil.Panel.Ports
open Single (Envelope Varies)
open Ward.Host.Probe (contract right bend)
variable {S V : ℝ → ℝ} {K c : ℝ}

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {Z : ι → ℝ → ℝ}

theorem stable (R : ℝ → ℝ) (hb : ∀ᶠ i in l, Bound C (Z i))
    (hv : ∀ x, 0 ≤ x → Tendsto (fun i => Z i x) l (𝓝 (S x)))
    (hd : ∀ x, 0 < x → Tendsto (fun i => deriv (Z i) x) l (𝓝 (deriv S x))) :
    Tendsto (fun i => correction R (Z i)) l (𝓝 (correction R S)) := by
  have hs : Varies C l Z S := ⟨hb.mono fun _ h => h.toEnvelope,hv⟩
  have hq : Tendsto (fun i => val (Z i)) l (𝓝 (val S)) := by
    simp only [← Centered.value_as_val]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (hb.mono fun _ h => h.charge_int.aestronglyMeasurable) (hb.mono fun _ h => h.charge)
      (integrableOn_const measure_Ioo_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hv _ (shell_pos hx).le).const_mul _
  have hm : Tendsto (fun i => massVal (Z i)) l (𝓝 (massVal S)) := by
    simp only [← Centered.mass_as_val]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C + C)
      (hb.mono fun _ h => h.insertion_int.aestronglyMeasurable)
      (hb.mono fun _ h => h.insertion)
      (integrableOn_const measure_Ioo_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ((hv _ (shell_pos hx).le).add ((hd _ (shell_pos hx)).const_mul _)).const_mul _
  exact ((((hs.slope 1).const_mul _).sub (((hs.value 1).const_mul _).const_mul _)).div_const _).add
    (((hq.mul_const _).sub ((hm.mul_const _).const_mul _)).div_const _)
end
end QED.ChainPilot.Twin.Share
end
