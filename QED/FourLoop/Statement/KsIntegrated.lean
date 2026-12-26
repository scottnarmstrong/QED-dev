/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsSecond
public import QED.FourLoop.SetOne.DispMirror

/-!
# The energy-first outer integral with both orders of the graded polarizations
-/

@[expose] public section

open Complex MeasureTheory Filter Topology Set
open QED.ChainProof QED.OneLoop QED.OneLoop.VertexLimit QED.Integration QED.WickModel
open QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtAssembly
open QED.TwoLoop.VPHalfAt QED.TwoLoop.VPHalfAtGen QED.ChainProof.HCBB2

open Matrix QED.Dirac QED.TwoLoop.LimitCovariance QED.TwoLoop.Bridge
open QED.TwoLoop.VPHalf QED.TwoLoop.PauliZeroLimit QED.ChainProof.HCSide
open QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink QED.TwoLoop.PauliZero
open scoped Real
open QED.TwoLoop.Insertion
open QED.ChainProof.SetASpec QED.Integration.Feynman QED.ChainPilot.Spectral
open QED.Graded QED.GradedProof.RPi4 QED.OrderNine QED.ChainPilot.Dispersion
namespace QED.ChainPilot.KS
noncomputable section


open QED.ChainProof.SetANestedAt

variable {P : Params} {D : Ct}

def mixedVertex : Amplitude := fun X E => Dispersion.vertex X (insertion X E)

theorem Physical.rep (h : Physical P) (hd : OrderNine.lower P D) :
    Representation P 2 (insertion P D) := by
  obtain ⟨a,b⟩ := (h.spectrum hd).attach h.pos le_rfl (h.simple hd)
  have ht : insertion P D = Dispersion.dressed P
      (Attach P (vp P D 1) (vp P D 2) + Attach P (vp P D 2) (vp P D 1)) := by
    funext ε k u v
    simp only [Dispersion.dressed,insertion,combine,Attach,sandwich,Pi.add_apply,mul_add,add_mul,
      Finset.sum_add_distrib]
  rw [ht]
  exact (b.add a).representation (by decide)

theorem Physical.metric (h : Physical P) (hd : OrderNine.lower P D) :
    MetricLimit (insertion P D) (R P P) := by
  intro t ht
  have hk : 0 < Minkowski.dot (spVec t) (spVec t) := (dot_spVec ht.le).symm ▸ ht
  have he := (h.isKernel hd).2 _ hk 2 2
  rw [dot_spVec ht.le] at he
  have hu : projector (spVec t) 2 2 = 1 := by
    simp [projector,gPhoton,Minkowski.metric,Spectral.lower,Minkowski.lower,spVec]
  simpa only [hu,mul_one] using he

theorem Physical.integrated (h : Physical P) (hd : OrderNine.lower P D) :
    Results P (mixedVertex P D) (R P P) ∧ Stable P.m (Dispersion.integrand P (insertion P D)) :=
  (h.rep hd).projects h.pos h.he (by decide) (h.metric hd)

theorem Physical.exact (h : Physical P) (hd : OrderNine.lower P D)
    {p' p : Vec} (hs : IsPairQ P.m p' p) :
    (∃ V, Approaches (mixedVertex P D p' p) V) ∧
    ∀ V, Approaches (mixedVertex P D p' p) V →
      (∃! F, IsFormFactorPair P.e P.m p' p V F) ∧
      ∀ F, IsFormFactorPair P.e P.m p' p V F → observable P F = (scalar P P (qsq p' p):ℂ) := by
  obtain ⟨a,b⟩ := (h.rep hd).form h.pos h.he (by decide) (h.metric hd) hs
  refine ⟨a,fun V hv => ⟨(b V hv).1,fun F hf => ?_⟩⟩
  rw [observable,(b V hv).2 F hf,scalar]
  push_cast
  ring
end
end QED.ChainPilot.KS
end
