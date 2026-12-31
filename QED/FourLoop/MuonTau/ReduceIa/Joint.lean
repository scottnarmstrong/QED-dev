module

public import QED.FourLoop.MuonTau.ReduceIa.Outer
public import QED.FourLoop.SetOne.TripleJoint

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open QED.WickModel QED.ChainProof.EG4 QED.ChainPilot QED.ChainPilot.Spectral
open QED.ChainPilot.Spectral.Path QED.TwoLoop QED.TwoLoop.NestedVP
open QED.TwoLoop.JointIntegralInvariance
open QED.Lepton (HeavyLepton leptonFlavors)
open QED.GradedProof.X2 (hmParams)

namespace QED.ChainPilot.Spectral.Path

variable {k : ℕ}

/-- Undo the affine momentum change of the chain route. -/
theorem transform_inverse (p : Vec) (r : Fin (k+1) → Vec) :
    transform p ((fun i => ∑ j, shiftMatrix k i j • r j) + fun i => if i = 0 then p else 0) = r := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [transform_zero]
    simp [shiftMatrix, Fin.sum_univ_succ, fun j : Fin k => Ne.symm j.succ_ne_zero]
  · rw [transform_succ]
    simp [shiftMatrix, Fin.sum_univ_succ, fun j : Fin k => Ne.symm j.succ_ne_zero, ite_smul]

end QED.ChainPilot.Spectral.Path

namespace QED.FourLoop.MuonTau

variable {n N k d : ℕ} {P : Params} {H : Fin n → HeavyLepton} {D : Terms n}
  {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
  {S : Shape k d} {X : Data C k d}

/-- The integrability premise of Evaluation, transported to the routed full flavour sum. -/
theorem ia_routed_joint (h : Valid X S) (hl : loopCount C = k+1)
    (hs : IsOnePI C ∧ VPChain.IsVPChain 3 C) (hc : Family.Ia.convergent P H D)
    (p' p : Vec) (μ i j : Index) {ε : ℝ} (hε : 0 < ε) :
    jointEnergyFirstIntegrable (k+1)
      (flavorRaw { hmParams P D with ε } (leptonFlavors P H) S p' p μ i j) := by
  let Q : Params := { hmParams P D with ε }
  have hk := kind_of_isVPChain hs.2
  have horder : Graded.gradedOrder κ (0 : Graded.Grading κ) = 9 := by
    rw [Graded.gradedOrder]
    simp [QED.ChainProof.Quick.order_sum_of_isVPChain hs.2]
  have hj := hc (g := 0) hs horder ε hε (fun _ => p') (fun _ => p) (fun _ => p'-p)
    (fun _ => i) (fun _ => j) (fun _ => μ)
  have he := QED.GradedProof.regulatedAmplitude_zero_eq { P with ε } Q (leptonFlavors P H) D C
    (fun t ht => absurd ((hk t.1).resolve_right t.2) ht) rfl rfl rfl rfl
    (fun t ht => by rcases hk t with e | e <;> rw [e] at ht <;> cases ht)
    (fun t ht => by rcases hk t with e | e <;> rw [e] at ht <;> cases ht)
    (fun _ _ => rfl)
  simp only [he] at hj
  rw [hl] at hj
  have hraw := jint_scale ((-1:ℂ)^k) hj
  have hh : (fun r => (-1:ℂ)^k * ((((2 * Real.pi) ^ (4*(k+1)) : ℝ) : ℂ)⁻¹ *
      Lepton.regulatedAmplitude₂ Q (leptonFlavors P H) C (fun _ => p) (fun _ => p'-p)
        (lineMomentum₂ C (fun _ => p') (fun _ => p) (fun _ => p'-p) r)
        (fun _ => i) (fun _ => j) (fun _ => μ))) =
      fun r => flavorRaw Q (leptonFlavors P H) S p' p μ i j (transform p r) := by
    funext r
    rw [h.forced, h.flavor_integrand _ _ rfl]
  rw [hh] at hraw
  have ht := jointEnergyFirstIntegrable_comp_matrix_add _ _ (shiftMatrix k)
    (by rw [det_shift]; simp) (fun i => if i = 0 then p else 0) hraw
  simpa only [transform_inverse] using ht

end QED.FourLoop.MuonTau
end
end
