/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphGroupD
public import QED.FourLoop.SetFour.RingIntegrable

/-!
# The graphs of IV(d) inside one integral at `ε > 0`

At admissible regulators, `ε > 0`, and counterterms that are renormalized on shell through order
`e⁴`, the integrands of the 18 graphs of group IV(d) are added inside one energy-first integral over
the four loop momenta.

* `insideD`: the integrand of the 18 graphs;
* `amplitudeIVd_inside`: the amplitude of the group is `1 / i` times the integral of this sum;
* `orders_graphD`: the sum over the six orders of the loop alone, with the place of the photon fixed.

The sum over the electron and its regulator fermions is inside the integrand.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open QED.ChainPilot.Mixed (Ends)
open Complex

namespace QED.FourLoop.Ring

/-- A finite double sum of integrable functions of the same loop momenta, inside the integral. -/
theorem sum_sum_integral {ι κ : Type*} [Fintype ι] [Fintype κ] {l : ℕ}
    (F : ι → κ → (Fin l → Momentum) → ℂ) (h : ∀ i a, jointEnergyFirstIntegrable l (F i a)) :
    jointEnergyFirstIntegrable l (fun ℓ => ∑ i, ∑ a, F i a ℓ) ∧
      ∑ i, ∑ a, jointEnergyFirstIntegral l (F i a) =
        jointEnergyFirstIntegral l fun ℓ => ∑ i, ∑ a, F i a ℓ := by
  have k (i : ι) := sum_integral Finset.univ (F i) fun a _ => h i a
  obtain ⟨h₁, h₂⟩ := sum_integral Finset.univ (fun i ℓ => ∑ a, F i a ℓ) fun i _ => (k i).1
  exact ⟨h₁, (Finset.sum_congr rfl fun i _ => (k i).2).trans h₂⟩

/-- Two integrable functions of the same loop momenta, inside one integral. -/
theorem add_integral {l : ℕ} {F G : (Fin l → Momentum) → ℂ}
    (hF : jointEnergyFirstIntegrable l F) (hG : jointEnergyFirstIntegrable l G) :
    jointEnergyFirstIntegrable l (fun ℓ => F ℓ + G ℓ) ∧
      jointEnergyFirstIntegral l F + jointEnergyFirstIntegral l G =
        jointEnergyFirstIntegral l fun ℓ => F ℓ + G ℓ := by
  have h := sum_integral Finset.univ ![F, G] (by intro x _; fin_cases x; exacts [hF, hG])
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- The integrand of the 18 graphs of IV(d). -/
noncomputable def insideD (P : Params) (D : Ct) (p' p : Momentum) (t : Ends)
    (ℓ : Fin 4 → Momentum) : ℂ :=
  ∑ i, ∑ a, raw P D (graphD i a) p' p t ℓ

variable {P : Params} {D : Ct} {ε : ℝ}

/-! ### The six orders of the loop -/

theorem integrable_graphD (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (i a) :
    jointEnergyFirstIntegrable 4 (raw { P with ε } D (graphD i a) p' p t) :=
  have ⟨_, _, h⟩ := routed_graphD i a
  h.integrable hp hd hε p' p t

theorem orders_graphD (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (a) :
    ∑ i, jointEnergyFirstIntegral 4 (raw { P with ε } D (graphD i a) p' p t) =
      jointEnergyFirstIntegral 4 fun ℓ => ∑ i, raw { P with ε } D (graphD i a) p' p t ℓ :=
  (sum_integral Finset.univ _ fun i _ => integrable_graphD hp hd hε p' p t i a).2

/-! ### The groups -/

theorem integrable_insideD (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) : jointEnergyFirstIntegrable 4 (insideD { P with ε } D p' p t) :=
  (sum_sum_integral _ (integrable_graphD hp hd hε p' p t)).1

/-- **Group IV(d) is one integral**: the six orders and the three places are inside. -/
theorem amplitudeIVd_inside (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (μ α β : Fin 4) : amplitudeIVd P D p' p ε μ α β =
      (1 / I) * jointEnergyFirstIntegral 4 (insideD { P with ε } D p' p (α, β, μ)) := by
  have h := (sum_sum_integral _ (integrable_graphD hp hd hε p' p (α, β, μ))).2
  refine Eq.trans ?_ (congrArg ((1 / I) * ·) h)
  simp only [amplitudeIVd, Finset.sum_apply, Matrix.sum_apply, graphAmplitude, Matrix.of_apply,
    Finset.mul_sum]

end QED.FourLoop.Ring

end
