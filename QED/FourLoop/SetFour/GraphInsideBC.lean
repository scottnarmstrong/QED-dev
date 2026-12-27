/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.GraphGroupB
public import QED.FourLoop.SetFour.GraphGroupC
public import QED.FourLoop.SetFour.GraphInside

/-!
# The graphs of IV(b) and IV(c) inside one integral at `ε > 0`

At admissible regulators, `ε > 0`, and counterterms that are renormalized on shell through order
`e⁴`, the integrands of the graphs of a group with the same number of loops are added inside one
energy-first integral.

* `insideB`, `insideC`: the integrands of the graphs of IV(b), IV(c) without counterterm, four loop
  momenta;
* `insideB'`, `insideC'`: the integrands of the graphs with one counterterm, three loop momenta;
* `amplitudeIVb_inside`, `amplitudeIVc_inside`: the amplitude of the group is `1 / i` times the
  integral of these sums;
* `orders_chordB`, …: the sum over the six orders of the loop alone, with the place of the photon or
  of the counterterm fixed.

The graphs with four and with three loop momenta stay in two integrals. The sum over the electron
and its regulator fermions is inside each integrand.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open QED.ChainPilot.Mixed (Ends)
open Complex

namespace QED.FourLoop.Ring

/-- The integrand of the 60 graphs of IV(b) without counterterm. -/
noncomputable def insideB (P : Params) (D : Ct) (p' p : Momentum) (t : Ends)
    (ℓ : Fin 4 → Momentum) : ℂ :=
  ∑ i, ∑ a, raw P D (chordB i a) p' p t ℓ

/-- The integrand of the 48 graphs of IV(b) with one counterterm. -/
noncomputable def insideB' (P : Params) (D : Ct) (p' p : Momentum) (t : Ends)
    (ℓ : Fin 3 → Momentum) : ℂ :=
  ∑ i, ∑ v, raw P D (currentB i v) p' p t ℓ + ∑ i, ∑ v, raw P D (massB i v) p' p t ℓ

/-- The integrand of the 48 graphs of IV(c) without counterterm. -/
noncomputable def insideC (P : Params) (D : Ct) (p' p : Momentum) (t : Ends)
    (ℓ : Fin 4 → Momentum) : ℂ :=
  ∑ i, ∑ a, raw P D (chordC i a) p' p t ℓ

/-- The integrand of the 30 graphs of IV(c) with one counterterm. -/
noncomputable def insideC' (P : Params) (D : Ct) (p' p : Momentum) (t : Ends)
    (ℓ : Fin 3 → Momentum) : ℂ :=
  ∑ i, ∑ v, raw P D (currentC i v) p' p t ℓ + ∑ i, ∑ v, raw P D (massC i v) p' p t ℓ

variable {P : Params} {D : Ct} {ε : ℝ}

/-! ### The six orders of the loop -/

theorem integrable_chordB (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (i a) :
    jointEnergyFirstIntegrable 4 (raw { P with ε } D (chordB i a) p' p t) :=
  have ⟨_, _, h⟩ := routed_chordB i a
  h.integrable hp hd hε p' p t

theorem orders_chordB (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (a) :
    ∑ i, jointEnergyFirstIntegral 4 (raw { P with ε } D (chordB i a) p' p t) =
      jointEnergyFirstIntegral 4 fun ℓ => ∑ i, raw { P with ε } D (chordB i a) p' p t ℓ :=
  (sum_integral Finset.univ _ fun i _ => integrable_chordB hp hd hε p' p t i a).2

theorem integrable_currentB (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (i v) :
    jointEnergyFirstIntegrable 3 (raw { P with ε } D (currentB i v) p' p t) :=
  have ⟨_, _, h⟩ := routed_currentB i v
  h.integrable hp hd hε p' p t

theorem orders_currentB (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (v) :
    ∑ i, jointEnergyFirstIntegral 3 (raw { P with ε } D (currentB i v) p' p t) =
      jointEnergyFirstIntegral 3 fun ℓ => ∑ i, raw { P with ε } D (currentB i v) p' p t ℓ :=
  (sum_integral Finset.univ _ fun i _ => integrable_currentB hp hd hε p' p t i v).2

theorem integrable_massB (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (i v) :
    jointEnergyFirstIntegrable 3 (raw { P with ε } D (massB i v) p' p t) :=
  have ⟨_, _, h⟩ := routed_massB i v
  h.integrable hp hd hε p' p t

theorem orders_massB (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (v) :
    ∑ i, jointEnergyFirstIntegral 3 (raw { P with ε } D (massB i v) p' p t) =
      jointEnergyFirstIntegral 3 fun ℓ => ∑ i, raw { P with ε } D (massB i v) p' p t ℓ :=
  (sum_integral Finset.univ _ fun i _ => integrable_massB hp hd hε p' p t i v).2

theorem integrable_chordC (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (i a) :
    jointEnergyFirstIntegrable 4 (raw { P with ε } D (chordC i a) p' p t) :=
  have ⟨_, _, h⟩ := routed_chordC i a
  h.integrable hp hd hε p' p t

theorem orders_chordC (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (a) :
    ∑ i, jointEnergyFirstIntegral 4 (raw { P with ε } D (chordC i a) p' p t) =
      jointEnergyFirstIntegral 4 fun ℓ => ∑ i, raw { P with ε } D (chordC i a) p' p t ℓ :=
  (sum_integral Finset.univ _ fun i _ => integrable_chordC hp hd hε p' p t i a).2

theorem integrable_currentC (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (i v) :
    jointEnergyFirstIntegrable 3 (raw { P with ε } D (currentC i v) p' p t) :=
  have ⟨_, _, h⟩ := routed_currentC i v
  h.integrable hp hd hε p' p t

theorem orders_currentC (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (v) :
    ∑ i, jointEnergyFirstIntegral 3 (raw { P with ε } D (currentC i v) p' p t) =
      jointEnergyFirstIntegral 3 fun ℓ => ∑ i, raw { P with ε } D (currentC i v) p' p t ℓ :=
  (sum_integral Finset.univ _ fun i _ => integrable_currentC hp hd hε p' p t i v).2

theorem integrable_massC (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (i v) :
    jointEnergyFirstIntegrable 3 (raw { P with ε } D (massC i v) p' p t) :=
  have ⟨_, _, h⟩ := routed_massC i v
  h.integrable hp hd hε p' p t

theorem orders_massC (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) (v) :
    ∑ i, jointEnergyFirstIntegral 3 (raw { P with ε } D (massC i v) p' p t) =
      jointEnergyFirstIntegral 3 fun ℓ => ∑ i, raw { P with ε } D (massC i v) p' p t ℓ :=
  (sum_integral Finset.univ _ fun i _ => integrable_massC hp hd hε p' p t i v).2

/-! ### The groups -/

theorem integrable_insideB (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) : jointEnergyFirstIntegrable 4 (insideB { P with ε } D p' p t) :=
  (sum_sum_integral _ (integrable_chordB hp hd hε p' p t)).1

/-- The graphs of IV(b) with one counterterm, inside one integral. -/
theorem sum_insideB' (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) : jointEnergyFirstIntegrable 3 (insideB' { P with ε } D p' p t) ∧
      ∑ i, ∑ v, jointEnergyFirstIntegral 3 (raw { P with ε } D (currentB i v) p' p t) +
        ∑ i, ∑ v, jointEnergyFirstIntegral 3 (raw { P with ε } D (massB i v) p' p t) =
          jointEnergyFirstIntegral 3 (insideB' { P with ε } D p' p t) := by
  obtain ⟨h₁, h₂⟩ := sum_sum_integral _ (integrable_currentB hp hd hε p' p t)
  obtain ⟨h₃, h₄⟩ := sum_sum_integral _ (integrable_massB hp hd hε p' p t)
  have h := add_integral h₁ h₃
  exact ⟨h.1, (congrArg₂ (· + ·) h₂ h₄).trans h.2⟩

/-- **Group IV(b) is two integrals**: one for all graphs without counterterm, one for all graphs
with a counterterm. The six orders of the loop are inside. -/
theorem amplitudeIVb_inside (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (μ α β : Fin 4) : amplitudeIVb P D p' p ε μ α β =
      (1 / I) * (jointEnergyFirstIntegral 4 (insideB { P with ε } D p' p (α, β, μ)) +
        jointEnergyFirstIntegral 3 (insideB' { P with ε } D p' p (α, β, μ))) := by
  have h₁ := (sum_sum_integral _ (integrable_chordB hp hd hε p' p (α, β, μ))).2
  have h₂ := (sum_insideB' hp hd hε p' p (α, β, μ)).2
  refine Eq.trans ?_ (congrArg ((1 / I) * ·) (congrArg₂ (· + ·) h₁ h₂))
  simp only [amplitudeIVb, Finset.sum_apply, Pi.add_apply, Matrix.sum_apply, Matrix.add_apply,
    graphAmplitude, Matrix.of_apply, Finset.mul_sum, mul_add, Finset.sum_add_distrib]

theorem integrable_insideC (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) : jointEnergyFirstIntegrable 4 (insideC { P with ε } D p' p t) :=
  (sum_sum_integral _ (integrable_chordC hp hd hε p' p t)).1

/-- The graphs of IV(c) with one counterterm, inside one integral. -/
theorem sum_insideC' (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (t : Ends) : jointEnergyFirstIntegrable 3 (insideC' { P with ε } D p' p t) ∧
      ∑ i, ∑ v, jointEnergyFirstIntegral 3 (raw { P with ε } D (currentC i v) p' p t) +
        ∑ i, ∑ v, jointEnergyFirstIntegral 3 (raw { P with ε } D (massC i v) p' p t) =
          jointEnergyFirstIntegral 3 (insideC' { P with ε } D p' p t) := by
  obtain ⟨h₁, h₂⟩ := sum_sum_integral _ (integrable_currentC hp hd hε p' p t)
  obtain ⟨h₃, h₄⟩ := sum_sum_integral _ (integrable_massC hp hd hε p' p t)
  have h := add_integral h₁ h₃
  exact ⟨h.1, (congrArg₂ (· + ·) h₂ h₄).trans h.2⟩

/-- **Group IV(c) is two integrals**: one for all graphs without counterterm, one for all graphs
with a counterterm. The six orders of the loop are inside. -/
theorem amplitudeIVc_inside (hp : Regulated P) (hd : lower P D) (hε : 0 < ε) (p' p : Momentum)
    (μ α β : Fin 4) : amplitudeIVc P D p' p ε μ α β =
      (1 / I) * (jointEnergyFirstIntegral 4 (insideC { P with ε } D p' p (α, β, μ)) +
        jointEnergyFirstIntegral 3 (insideC' { P with ε } D p' p (α, β, μ))) := by
  have h₁ := (sum_sum_integral _ (integrable_chordC hp hd hε p' p (α, β, μ))).2
  have h₂ := (sum_insideC' hp hd hε p' p (α, β, μ)).2
  refine Eq.trans ?_ (congrArg ((1 / I) * ·) (congrArg₂ (· + ·) h₁ h₂))
  simp only [amplitudeIVc, Finset.sum_apply, Pi.add_apply, Matrix.sum_apply, Matrix.add_apply,
    graphAmplitude, Matrix.of_apply, Finset.mul_sum, mul_add, Finset.sum_add_distrib]

end QED.FourLoop.Ring

end
