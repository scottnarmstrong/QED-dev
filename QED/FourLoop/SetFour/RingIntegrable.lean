/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetFour.RingEntry
public import QED.FourLoop.Groups.SplitLevel

/-!
# The integrand of a graph with a closed loop is integrable at `ε > 0`

`raw P D H p' p t` is the integrand of a graph in the momenta of the host `H`, with the sum over
the electron and its Pauli–Villars regulator fermions inside. At admissible regulators, `ε > 0`,
and counterterms whose levels `0` and `1` do not depend on the flavour, its energy-first integral
exists, if a row of the table of all graphs of order nine is routed by the host
(`Routed.integrable`). So the integrals of finitely many hosts with the same number of loops can be
added under the integral sign (`sum_integral`).

The sum over the flavours has to stay inside: nothing is said here about the integrand of a single
flavour.
-/

@[expose] public section

open QED.WickModel QED.OrderNine QED.OrderNine.Campaign QED.TwoLoop
open QED.ChainPilot.Mixed (Ends)

namespace QED.FourLoop.Ring

variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ} {H : Host}
  {X : Data C H} {gr : Graded.Grading κ} {P : Params} {D : Ct}

/-- **The integrand of a host is integrable at `ε > 0`**, for a one-particle irreducible graph of
order nine. -/
theorem Valid.integrable (h : Valid X gr) (hw : Wired H) (hc : Conserved X) (hi : Invertible X)
    (hI : IsOnePI C) (hg : Graded.gradedOrder κ gr = 9) (hp : Regulated P) (hε : 0 < P.ε)
    (hu : PowerCounting.Uniform (flavors P) D 2) (p' p : Momentum) (t : Ends) :
    jointEnergyFirstIntegrable H.l (raw P D H p' p t) := by
  have hr := ChainProof.SetANest.jointEnergyFirstIntegrable_of_routing P (flavors P) D C gr h.loops
    (h.mom p' p) (h.conserved p' p · hc) (matrix X) hi.unit (offset X p' p) (h.map p' p)
    (fun _ => t.1) (fun _ => t.2.1) (fun _ => t.2.2)
    (ClassLimit.jointEnergyFirstIntegrable_const_mul _
      (jointEnergyFirstIntegrable_nine hp hε hu hg hI p' p _ _ _))
  have hs := ClassLimit.jointEnergyFirstIntegrable_const_mul (WickModel.fermionSign C : ℂ) hr
  rwa [funext fun ℓ => h.integrand hw P D p' p t ℓ] at hs

/-- **The integrand of a host that routes a row of the table is integrable** at every `ε > 0`, for
admissible regulators and counterterms renormalized on shell through order `e⁴`. -/
theorem Routed.integrable {e : Entry N} (h : Routed e H) (hp : Regulated P) (hd : lower P D)
    {ε : ℝ} (hε : 0 < ε) (p' p : Momentum) (t : Ends) :
    jointEnergyFirstIntegrable H.l (raw { P with ε := ε } D H p' p t) := by
  obtain ⟨X, h, hw, hc, hi⟩ := h
  exact h.integrable (P := { P with ε := ε }) hw hc hi e.irreducible e.degree
    ⟨hp.he, hp.hm, hp.hγ, hp.hΛ, hp.h₁, hp.h₂, hp.ha, hp.hb⟩ hε (PowerCounting.uniform hd _) p' p t

/-- **Finitely many graphs with the same loop momenta may be added inside the integral.** -/
theorem sum_integral {ι : Type*} {l : ℕ} (s : Finset ι) (F : ι → (Fin l → Momentum) → ℂ)
    (h : ∀ i ∈ s, jointEnergyFirstIntegrable l (F i)) :
    jointEnergyFirstIntegrable l (fun ℓ => ∑ i ∈ s, F i ℓ) ∧
      ∑ i ∈ s, jointEnergyFirstIntegral l (F i) =
        jointEnergyFirstIntegral l fun ℓ => ∑ i ∈ s, F i ℓ :=
  ⟨GradedProof.X0.jointEnergyFirstIntegrable_sum' s h, by
    simpa only [one_mul] using
      (GradedProof.SE2.jointEnergyFirstIntegral_sum s (fun _ => 1) F h).symm⟩

end QED.FourLoop.Ring

end
