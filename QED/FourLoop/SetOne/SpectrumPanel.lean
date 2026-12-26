/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.SpectrumExtract
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two-loop form factor acts through the transverse tensor at all seventeen sites
-/

@[expose] public section
open MeasureTheory Filter Topology Set Complex QED.WickModel
open QED.ChainPilot.Spectral QED.OrderNine
namespace QED.ChainPilot.Dispersion.Continuation
noncomputable section
variable {P : Params} {D : Ct} {m M x ε s : ℝ} {z : ℂ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
open QFT.Fold.Extension (height)
open QED.TwoLoop.VPHalfAtAssembly
open QED.ChainPilot.Marked.Coil.Tube.Second (threshold threshold_pos form canonical)
variable {f : ℂ → ℂ}
open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Marked.Coil.Tube (strip tensor transverse)
open QED.ChainPilot.Marked.Coil.Tube.Second (Boundary)
open QED.ChainProof.RepsIntBB
open QED.PowerCounting (Space pack)
open QED.ChainProof.RepsIntBB (mk)
open QED.OrderNine.Campaign
variable {p' p : Momentum}

def link (f : ℂ → ℂ) : Panel.Link := fun k a => I * f (dotC k k) * tensor k a

theorem inside (hm : 0 < m) (hz : z ∈ strip m) (u : Space) :
    dotC (mk z u) (mk z u) ∈ region m := by
  change -(m^2) < height _
  rw [Panel.Photon.diagonal]
  have h : |transverse z| < m/2 := hz
  have ht := pow_lt_pow_left₀ (h.trans (half_lt_self hm)) (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs] at ht
  linarith [sq3_nonneg u,sq_nonneg z.im]

theorem Expansion.boundary (h : Expansion (threshold P) 1 f) (hp : Regulated P)
    (hf : Matches P f) : Boundary P (link f) := by
  have hm := threshold_pos hp
  intro u a
  constructor
  · intro z hz
    have hd : AnalyticAt ℂ (fun z => dotC (mk z u) (mk z u)) z := by
      simp only [dotC_mk]
      exact (analyticAt_id.pow 2).neg.add analyticAt_const
    exact (analyticAt_const.mul
      ((h.holomorphic hm _ (inside hm hz u)).comp (f:=fun z => dotC (mk z u) (mk z u)) hd)).mul (Panel.Photon.tensor_analytic a u z)
  intro b hb
  have hi := inside hm (Tube.on_real hb) u
  rw [← cv_cons,dotC_cv] at hi
  have hs : -(threshold P^2) < Minkowski.dot (Fin.cons b u) (Fin.cons b u) := by
    change -(threshold P^2) < height _ at hi
    simpa only [height,ofReal_re,ofReal_im,mul_zero,sub_zero] using hi
  rw [link,← cv_cons,dotC_cv,hf _ hs,pack]

theorem Expansion.apply (h : Expansion (threshold P) 1 f) (hf : Matches P f)
    (hp : KS.Physical P) (hd : OrderNine.lower P D) (hb : band P p' p) :
    Panel.Result .IIa Panel.shapesIIa P D p' p (link f) :=
  (h.boundary hp.toRegulated hf).replace hp hd hb

theorem formula (hp : KS.Physical P) (hd : OrderNine.lower P D) :
    ∃ f, Expansion (threshold P) 1 f ∧ Matches P f ∧
      ∀ p' p, band P p' p → Panel.Result .IIa Panel.shapesIIa P D p' p (link f) := by
  obtain ⟨f,hf,hv⟩ := exists_expansion hp hd
  exact ⟨f,hf,hv,fun _ _ => hf.apply hv hp hd⟩
end
end QED.ChainPilot.Dispersion.Continuation
end
