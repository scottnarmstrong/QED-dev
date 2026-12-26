/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.BubbleOuter
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A fixed-prescription reduction for any length of bubble chain

This is an identity between well-defined energy-first integrals, including
the O(ε) tensor in each bubble. It starts with explicit routed components.
Reindexing the Wick sum into those components and removing the Feynman
prescription are separate problems.
-/

@[expose] public section
open MeasureTheory QED.ChainProof.HCLimit QED.ChainProof.RepsIntBB
open QED.TwoLoop.JointIntegralInvariance QED.OneLoop QED.WickModel
namespace QED.ChainPilot.Energy
noncomputable section

variable {n r : ℕ} (D : Data n r) (P : Params) (h : ℕ)

def energies (v : Fin (n+1) → Spatial) :=
  ∫ τ, realTerm D P h (joinMomenta τ v)

theorem separate (hj : TwoLoop.jointEnergyFirstIntegrable (n+1) (realTerm D P h))
    (w : Spatial) (v : Fin n → Spatial) :
    energies D P h (Fin.cons w v) =
      ∫ t : ℝ, outer D P h (Fin.cons t w) * ∏ i, slice P w (indices D i) t (v i) := by
  have hi : Integrable fun τ => realTerm D P h (joinMomenta τ (Fin.cons w v)) :=
    hj.1 (Fin.cons w v)
  obtain ⟨hi',he⟩ := split_succ _ hi
  rw [energies,he,integral_prod _ hi']
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [realTerm,term,joinMomenta,Function.comp_apply,Fin.cons_zero,Fin.cons_succ,vpC_cv]
  rw [integral_const_mul]
  have hprod := integral_fintype_prod_eq_prod
    (fun (i : Fin n) (x : ℝ) =>
      vacuumPolarizationIntegrand P P.ε (Fin.cons t w) (Fin.cons x (v i)) (D.left i) (D.right i))
    (μ := fun _ => volume)
  rw [volume_pi,hprod]
  rfl

theorem nested (hp : Regular P) (deg : r + 4*n + 4 ≤ 4*h)
    (hj : TwoLoop.jointEnergyFirstIntegrable (n+1) (realTerm D P h)) :
    TwoLoop.NestedVP.IntegrableD (reduced D P h) ∧
    TwoLoop.jointEnergyFirstIntegral (n+1) (realTerm D P h) =
      energyFirstIntegral (reduced D P h) := by
  have decay (w : Spatial) := (decays_outer D P h hp.he w).mono (n':=4*n+6) (by omega)
  have hi : Integrable (energies D P h) := hj.2
  obtain ⟨hi',he⟩ := split_succ _ hi
  have heq : (fun w : Spatial => ∫ v : Fin n → Spatial, energies D P h (Fin.cons w v)) =ᵐ[volume]
      (fun w => ∫ t : ℝ, reduced D P h (Fin.cons t w)) := by
    filter_upwards [(integrable_prod_iff hi'.aestronglyMeasurable).mp hi' |>.1] with w hw
    simp only [separate D P h hj] at hw ⊢
    exact iterated hp w n (indices D) (fun t => outer D P h (Fin.cons t w))
      (time_meas D P h hp.he w) (decay w) hw
  constructor
  · exact ⟨fun w => remaining hp w n (indices D) (fun t => outer D P h (Fin.cons t w))
        (time_meas D P h hp.he w) (decay w), hi'.integral_prod_left.congr heq⟩
  change (∫ v, energies D P h v) = _
  rw [he, integral_prod _ hi']
  exact integral_congr_ae heq

/-- The subtracted photon and the scalar monomials of photon counterterms
have enough decay for the joint integral and the nested formula. -/
theorem chain_reduction (hp : Regular P) (n d : ℕ) (cfg : Data n (2*d)) (hpos : 1 ≤ n+d) :
    TwoLoop.jointEnergyFirstIntegrable (n+1) (realTerm cfg P (n+d+1)) ∧
    TwoLoop.NestedVP.IntegrableD (reduced cfg P (n+d+1)) ∧
    TwoLoop.jointEnergyFirstIntegral (n+1) (realTerm cfg P (n+d+1)) =
      energyFirstIntegral (reduced cfg P (n+d+1)) := by
  have hh := chain P n d cfg hpos hp.he hp.pv₁ hp.pv₂
  exact ⟨hh, nested cfg P _ hp (by omega) hh⟩

def tensor (k : Vec) (a : Pair) : ℂ :=
  Complex.I * TwoLoop.VPHalfAt.vpLoopEps P P.ε (Minkowski.dot k k) *
    ((Minkowski.dot k k * Minkowski.metric a.1 a.2 - k a.1*k a.2 : ℝ) : ℂ) +
    (P.ε : ℂ) * TwoLoop.VPHalfAt.vpExtraEps P P.ε (Minkowski.dot k k) *
      (Minkowski.metric a.1 a.2 : ℂ)

/-- The specialization needed for all four-loop I(a) data. n counts
the bubbles, 3−n the photon counterterms. -/
theorem triple_reduction (hp : Regular P) (n : ℕ) (hn : n ≤ 3) (cfg : Data n (2*(3-n))) :
    TwoLoop.jointEnergyFirstIntegrable (n+1) (realTerm cfg P 4) ∧
    TwoLoop.NestedVP.IntegrableD (fun k =>
      outer cfg P 4 k * ∏ i, tensor P k (indices cfg i)) ∧
    TwoLoop.jointEnergyFirstIntegral (n+1) (realTerm cfg P 4) =
      energyFirstIntegral (fun k => outer cfg P 4 k * ∏ i, tensor P k (indices cfg i)) := by
  have hi := triple P n hn cfg hp.he hp.pv₁ hp.pv₂
  have hh := nested cfg P 4 hp (by omega) hi
  have heq : reduced cfg P 4 = fun k => outer cfg P 4 k * ∏ i, tensor P k (indices cfg i) := by
    funext k
    unfold reduced tensor
    simp only [piEps_eq hp.hm hp.hm₁ hp.hm₂ hp.pv₁ hp.pv₂ hp.he]
  rw [heq] at hh
  exact ⟨hi,hh⟩

end
end QED.ChainPilot.Energy
end
