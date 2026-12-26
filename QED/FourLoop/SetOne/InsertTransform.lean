/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.InsertBound
public import QED.ChainProof.SetCRegBndReg
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A spectral convergence theorem for the regulated two-loop vertex
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.Corner
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS
namespace QED.ChainPilot.Insert
noncomputable section

open QED.WickModel (Params)

abbrev Cut := ℝ × ℝ
abbrev photon : Filter Cut := (𝓝[>] 0) ×ˢ atTop
abbrev Kernel := ℝ → ℝ → ℝ → ℝ

def outer (P : Params) : Kernel := setCKerRe P (uBD P)
def damp (w : ℝ → ℝ) (z : ℝ) := |w z| / √(mass z)
def Damped (w : ℝ → ℝ) := Measurable w ∧ Integrable (damp w) μ

def kernel (a : Kernel) (s : ℝ) (p : Cut) (z : ℝ) := a p.1 p.2 (s*mass z)
def line (a : Kernel) (s : ℝ) (w : ℝ → ℝ) (p : Cut) (z : ℝ) := w z * kernel a s p z
def reg (a : Kernel) (s : ℝ) (w : ℝ → ℝ) (p : Cut) := ∫ z, line a s w p z ∂μ

variable {a : Kernel} {s : ℝ} {w : ℝ → ℝ}

theorem supported (hs : 1 ≤ s) {z : ℝ} (hz : z ∈ J) : 4 ≤ s*mass z :=
  (mass_lower hz).trans (le_mul_of_one_le_left (by linarith [mass_lower hz]) hs)

theorem operator (h : IsRegPieceAE a setCKKernelPairSum) (hs : 1 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in photon, AEStronglyMeasurable (kernel a s p) μ ∧
      ∀ᵐ z ∂μ, |kernel a s p z| ≤ C / √(mass z) := by
  obtain ⟨C,δ,L,hδ,hC⟩ := h.bound
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [h.meas,eventually_regRange hδ L] with p hm hp
  constructor
  · have hf : Measurable (fun z => a p.1 p.2 (max (s*mass z) 4)) :=
      hm.comp (measurable_const.mul mass_meas)
    refine hf.aestronglyMeasurable.congr ?_
    filter_upwards [inside] with z hz
    rw [max_eq_left (supported hs hz)]
    rfl
  · have hb := ae_setCKSpecMass hs (hC p.1 p.2 hp.1 hp.2.1 hp.2.2)
    change ∀ᵐ z ∂μ, |kernel a s p z| ≤ C/√(s*mass z) at hb
    filter_upwards [inside,hb] with z hz hv
    refine hv.trans (div_le_div₀ (abs_nonneg _) (le_abs_self _)
      (zero_lt_one.trans_le (mass_one hz)) ?_)
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (by linarith [mass_lower hz]) hs)

theorem line_bound {p : Cut} {C : ℝ} (ha : ∀ᵐ z ∂μ, |kernel a s p z| ≤ C/√(mass z))
    (w : ℝ → ℝ) :
    ∀ᵐ z ∂μ, ‖line a s w p z‖ ≤ C * damp w z := by
  filter_upwards [ha] with z hz
  rw [line,Real.norm_eq_abs,abs_mul,damp]
  exact (mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans_eq (by ring)

theorem transform (h : IsRegPieceAE a setCKKernelPairSum) (hs : 1 ≤ s) (hw : Damped w) :
    (∀ᶠ p in photon, Integrable (line a s w p) μ) ∧
    Tendsto (reg a s w) photon (𝓝 (∫ z, w z * setCKKernelPairSum (s*mass z) ∂μ)) := by
  obtain ⟨C,_,hc⟩ := operator h hs
  have hmaj := hw.2.const_mul C
  have hm : ∀ᶠ p in photon, AEStronglyMeasurable (line a s w p) μ :=
    hc.mono fun _ hp => hw.1.aestronglyMeasurable.mul hp.1
  have hb := hc.mono fun _ hp => line_bound hp.2 w
  refine ⟨(hm.and hb).mono fun _ hp => hmaj.mono' hp.1 hp.2,?_⟩
  refine tendsto_integral_filter_of_dominated_convergence _ hm hb hmaj ?_
  filter_upwards [inside] with z hz
  exact (h.lim _ (supported hs hz)).const_mul (w z)

theorem damped_profile (h : Bound rhoRoot 204) (hs : 1 ≤ s) :
    Damped (profile s) := by
  have hm : Measurable (damp (profile s)) := by
    have := profile_meas s
    have := mass_meas
    unfold damp;fun_prop
  refine ⟨profile_meas _,(h.1.add (integrable_const (log s))).mono' hm.aestronglyMeasurable ?_⟩
  filter_upwards [inside] with z hz
  rw [Real.norm_eq_abs,damp,abs_of_nonneg (by positivity)]
  exact profile_bound hs hz

end
end QED.ChainPilot.Insert
end
