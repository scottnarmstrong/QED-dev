/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Openness under simultaneous changes of external momenta and contour
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Plane
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
open QED.GradedProof.X0 QED.TwoLoop.Routing
variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
open QED.Graded QED.TwoLoop.Relabel
open scoped Classical
open QED.OrderNine QED.GradedProof.RPi4
variable {P : Params} {u : Space}
open QED.Numerical.Level
open Minkowski (dot dot_eq)
variable {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {F : Type} {Φ : Lepton.Flavors F} {D : Counterterms F} {g : Grading κ}
variable {q : Line C → Vec} {A : ℂ → Mat}

variable {a : Row L} {p₀ p₁ : Vec} {m : ℝ}

theorem Lower.joint (hl : Lower U a p₀ m K) (hk : 0 < K)
    (h : ‖V-U‖ + ‖p₁-p₀‖ ≤ margin K (growthAt U p₀)) : Lower V a p₁ m (2*K) := by
  intro x
  let r := reading a x
  have hn := one_le_nu r
  have he : point V p₁ r = point U p₀ r + ((V-U) *ᵥ cv r + cv (p₁-p₀)) := by
    unfold point
    rw [Matrix.sub_mulVec,cv_sub]
    abel
  change (nu r)^2 ≤ 2*K*‖denC m 0 (point V p₁ r)‖
  rw [he]
  refine relative hk (growth_pos _ _) hn ?_ (point_le _ _ _) (hl x)
  apply (norm_add_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by linarith))
  rw [add_mul]
  exact add_le_add (applied _ _) ((cv_norm _).trans (le_mul_of_one_le_right (norm_nonneg _) hn))

theorem Good.joint (h : Good P Φ q U) :
    ∀ᶠ z : (Line C → Vec) × Mat in 𝓝 (q,U), Good P Φ z.1 z.2 := by
  choose b hb hl using h
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun z : (Line C → Vec) × Mat => ‖z.2 - U‖ + ‖z.1 i - q i‖) :=
    (continuous_snd.sub continuous_const).norm.add
      (((continuous_apply i).comp continuous_fst).sub continuous_const).norm
  have ht : ∀ᶠ z : (Line C → Vec) × Mat in 𝓝 (q,U),
      ‖z.2 - U‖ + ‖z.1 i - q i‖ < margin (b i) (growthAt U (q i)) :=
    hc.continuousAt.eventually_lt continuousAt_const (by
      simpa using margin_pos (hb i) (growth_pos U (q i)))
  exact ht.mono fun z hz => ⟨2*b i,mul_pos (by norm_num) (hb i),fun m hm =>
    (hl i m hm).joint (hb i) hz.le⟩

theorem along_compact {X : Type} [TopologicalSpace X] [CompactSpace X]
    {A : X → Mat} (hA : Continuous A) {Q : ℝ → Line C → Vec}
    (hQ : ContinuousAt Q 0) (h : ∀ x, Good P Φ (Q 0) (A x)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, Good P Φ (Q t) (A x) := by
  suffices hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Set.univ, Good P Φ (Q t) (A x) by simpa using hh
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro x _
  have ht : Tendsto (fun z : ℝ × X => (Q z.1,A z.2)) (𝓝 (0,x)) (𝓝 (Q 0,A x)) :=
    (hQ.tendsto.comp (continuous_fst.tendsto _)).prodMk_nhds
      ((hA.comp continuous_snd).tendsto _)
  exact ht.eventually (h x).joint

end
end QED.PowerCounting.Plane
end
