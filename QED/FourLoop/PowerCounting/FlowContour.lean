/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from QED/ChainProof/SetALinkIntVRot.lean at general loop count.
-/
module

public import QED.FourLoop.PowerCounting.FlowFields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both integration stages and an absolutely convergent contour formula
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
variable {L : ℕ}
abbrev Loops (L : ℕ) := Fin L → Fin 4 → ℝ
abbrev CLoops (L : ℕ) := Fin L → Fin 4 → ℂ

def tilted (s : ℝ) (ℓ : Loops L) : CLoops L :=
  tilt (1 + (s:ℂ)*I) (fun i => ℓ i 0) (fun i => Fin.tail (ℓ i))

/-- A single contour works for all summands. The last integral is a Lebesgue
integral over all 4L variables. Its Jacobian is part of the equality. -/
def Rotates (s : ℝ) (f : Loops L → ℂ) :=
  jointEnergyFirstIntegrable L f ∧ ∃ G : CLoops L → ℂ,
    (∀ ℓ, G (fun i => cv (ℓ i)) = f ℓ) ∧
    (∀ v τ, ∀ z ∈ rotRect s, DifferentiableAt ℂ G (tilt z τ v)) ∧
    Integrable (fun ℓ => G (tilted s ℓ)) ∧
    jointEnergyFirstIntegral L f = (1 + (s:ℂ)*I)^L * ∫ ℓ, G (tilted s ℓ)

theorem join {K : Loops L → ℂ} (h : Integrable K) :
    (Integrable (fun v : Fin L → Fin 3 → ℝ => ∫ τ, K (joinMomenta τ v))) ∧
    (∫ v : Fin L → Fin 3 → ℝ, ∫ τ, K (joinMomenta τ v)) = ∫ ℓ, K ℓ := by
  have hj := ChainPilot.Energy.join_measure L
  have hi := (hj.integrable_comp h.aestronglyMeasurable).mpr h
  refine ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans ?_⟩
  have hh := integral_map hj.measurable.aemeasurable (f:=K)
    (by rw [hj.map_eq]; exact h.aestronglyMeasurable)
  rw [hj.map_eq] at hh
  exact hh.symm

theorem jef_of_rot (G : (Fin L → Fin 4 → ℂ) → ℂ) {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hsh : s < h)
    (hd : ∀ v τ, ∀ z ∈ rotRect h, DifferentiableAt ℂ G (tilt z τ v))
    {g : (Fin L → ℝ) → ℝ} (hg : Integrable g)
    (hb : ∀ v, ∃ K, ∀ z ∈ rotRect h, ∀ τ, ‖G (tilt z τ v)‖ ≤ K * g τ)
    {g₄ : (Fin L → Fin 4 → ℝ) → ℝ} (hg₄ : Integrable g₄)
    (hb₄ : ∀ ℓ : Fin L → Fin 4 → ℝ,
      ‖G (tilt (1 + s * I) (fun s => ℓ s 0) (fun s => Fin.tail (ℓ s)))‖ ≤ g₄ ℓ) :
    Rotates s fun ℓ => G fun s => cv (ℓ s) := by
  have hreal : ∀ (τ : Fin L → ℝ) (v : Fin L → Fin 3 → ℝ),
      (G fun s => cv (Fin.cons (τ s) (v s) : Fin 4 → ℝ)) = G (tilt 1 τ v) := fun τ v => by
    rw [tilt_one]
  have hcont : ∀ z ∈ rotRect h, ∀ v, Continuous fun τ => G (tilt z τ v) := fun z hz v =>
    continuous_iff_continuousAt.2 fun τ => ContinuousAt.comp (f := fun τ => tilt z τ v)
      (hd v τ z hz).continuousAt (continuous_tilt_tau z v).continuousAt
  have hrot : ∀ v, ∫ τ, G (tilt 1 τ v) = (1 + s * I) ^ L * ∫ τ, G (tilt (1 + s * I) τ v) := by
    intro v
    obtain ⟨K, hK'⟩ := hb v
    exact integral_eq_rotate (f := fun z' τ => G (tilt z' τ v))
      (fun z' τ r _ => by simp only [tilt_smul]) hh (hg.const_mul K) hK'
      (fun τ z' hz => DifferentiableAt.comp (g := G) (f := fun w => tilt w τ v) z'
        (hd v τ z' hz) (differentiableAt_tilt τ v z'))
      (fun z' hz => (hcont z' hz v).aestronglyMeasurable) hs hsh
  have hK : Integrable fun ℓ : Fin L → Fin 4 → ℝ =>
      G (tilt (1 + s * I) (fun s => ℓ s 0) (fun s => Fin.tail (ℓ s))) := by
    have hz : (1 + (s : ℂ) * I) ∈ rotRect h := one_add_mem_rotRect hs.le hsh.le
    refine hg₄.mono' ?_ (Filter.Eventually.of_forall hb₄)
    refine (continuous_iff_continuousAt.2 fun ℓ => ContinuousAt.comp (g := G)
      (f := fun ℓ : Fin L → Fin 4 → ℝ => tilt (1 + s * I) (fun s => ℓ s 0)
        (fun s => Fin.tail (ℓ s))) ?_ (continuous_tilt _).continuousAt).aestronglyMeasurable
    exact (hd _ _ _ hz).continuousAt
  have hjoin : ∀ v, (fun τ => G (tilt (1 + s * I) (fun s => joinMomenta τ v s 0)
      (fun s => Fin.tail (joinMomenta τ v s)))) = fun τ => G (tilt (1 + s * I) τ v) := by
    intro v
    funext τ
    simp [joinMomenta]
  have ha := join hK
  simp only [hjoin] at ha
  refine ⟨⟨fun v => ?_, ?_⟩, G, fun _ => rfl, ?_, hK, ?_⟩
  · simp only [hreal]
    obtain ⟨K, hK'⟩ := hb v
    exact (hg.const_mul K).mono' (hcont 1 (one_mem_rotRect hh.le) v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun τ => hK' 1 (one_mem_rotRect hh.le) τ)
  · simp only [hreal,hrot]
    exact ha.1.const_mul _
  · intro v τ z hz
    exact hd v τ z ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans hsh.le⟩
  · simp only [jointEnergyFirstIntegral,hreal,hrot,integral_const_mul,ha.2]
    rfl

end
end QED.PowerCounting
end
