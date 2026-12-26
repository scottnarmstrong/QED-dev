/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FlowCriteria
public import QED.FourLoop.PowerCounting.FlowValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contour rotation and both integration stages for arbitrary connected contractions
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Bridge
open Complex (I)
open scoped Classical
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (pIn : Fin nf → Vec) (kIn : Fin na → Vec) (k : Line C → Vec)
variable (αOut βIn : Fin nf → Fin 4) (μ : Fin na → Fin 4)
open QED.TwoLoop.Relabel QED.TwoLoop
variable (pOut : Fin nf → Vec) {s : ℝ}

/-- The verified integrability conditions for every affinely routed summand. -/
theorem rotate_piece (hc : External C) (ha : Permitted α β C)
    {a : Masses (FermionLine C)} (h : paid (massCount α β) a) (hε : 0 < P.ε) (hs : 0 < s)
    (ht : s < width P.ε (extPart C pOut pIn kIn)) (w : ℂ) :
    Rotates (L:=n C) s fun ℓ => w * (skeleton P Φ D g α β lor (lineMomentum₂ C pOut pIn kIn ℓ) *
      denoms P.ε a (fun f => lineMomentum₂ C pOut pIn kIn ℓ (.inl f))) := by
  obtain ⟨h₁,h₄⟩ := both hc (adequate P α β ha h)
  have hh := lines (coefficients C) (extPart C pOut pIn kIn) (full P a) (degrees α β C)
    (numerators P Φ D g α β lor C) (polynomial P Φ D g α β lor) (proper P α β ha h)
    h₁ h₄ hε hs ht w
  exact hh.congr fun ℓ => by rw [pieces]; simp only [momentum_eq]

variable [Fintype F]

theorem rotate_term (hc : External C) (hv : PV Φ.mass Φ.coeff)
    (hε : 0 < P.ε) (hs : 0 < s) (ht : s < width P.ε (extPart C pOut pIn kIn)) :
    Rotates (L:=n C) s fun ℓ => term P Φ D g α β lor (lineMomentum₂ C pOut pIn kIn ℓ) := by
  by_cases ha : Permitted α β C
  · obtain ⟨W⟩ := closed Φ hv (massCount (C:=C) α β) (parity α β)
    have hh := Rotates.sum (L:=n C) Finset.univ _ fun r _ =>
      rotate_piece P Φ D g α β lor pIn kIn pOut hc ha (paid_map Φ (W.pass r)) hε hs ht (W.weight r)
    refine hh.congr fun ℓ => ?_
    rw [term,value_real Φ W hε,Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · refine (Rotates.zero s).congr fun ℓ => ?_
    rw [term,skeleton,forbidden P Φ D g α β lor ha (fun f => lineMomentum₂ C pOut pIn kIn ℓ (.inl f)),
      zero_mul,zero_mul]

variable [DecidableEq F]

/-- The integrand is the one in the frozen definition (G₄), summed over flavors before
integration. The tilt width depends on the routing shift and prescription only. -/
theorem rotation (hc : External C) (hd : Shared Φ D g C)
    (hv : PV Φ.mass Φ.coeff) (hε : 0 < P.ε) (hs : 0 < s)
    (ht : s < width P.ε (extPart C pOut pIn kIn)) :
    Rotates (L:=n C) s fun ℓ => Graded.regulatedAmplitude P Φ D C g pIn kIn
      (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ := by
  have h := Rotates.sum (L:=n C) Finset.univ _ fun a _ => Rotates.sum Finset.univ _ fun b _ =>
    Rotates.sum Finset.univ _ fun l _ =>
      Rotates.scale (boundary P Φ D g a b l pIn kIn αOut βIn μ C)
        (rotate_term P Φ D g a b l pIn kIn pOut hc hv hε hs ht)
  exact h.congr fun ℓ => combine P Φ D g pIn kIn _ αOut βIn μ hd hε.ne'

theorem regularity (hc : External C) (hd : Shared Φ D g C)
    (hv : PV Φ.mass Φ.coeff) (hε : 0 < P.ε) :
    jointEnergyFirstIntegrable (n C) fun ℓ => Graded.regulatedAmplitude P Φ D C g pIn kIn
      (lineMomentum₂ C pOut pIn kIn ℓ) αOut βIn μ := by
  have hh := width_pos hε (extPart C pOut pIn kIn)
  exact (rotation P Φ D g pIn kIn αOut βIn μ pOut hc hd hv hε (half_pos hh) (half_lt_self hh)).regular

end
end QED.PowerCounting
end
