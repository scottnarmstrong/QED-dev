/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.PlaneHol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform integrable domination on analytic families of tilted planes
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
variable {D : Ct} {p' p : Vec} {A : ℝ}
open Matrix QED.Dirac QED.OneLoop QED.TwoLoop.LimitCovariance
open Wick (FermionVertex PhotonSlot VertexKind)
variable {M : Matrix (Fin 4) (Fin 4) ℝ} {S T : Matrix (Fin 4) (Fin 4) ℂ}
open QED.PowerCounting.Frame Metric
open scoped Matrix.Norms.Operator
variable {U V W : Mat} {B K R : ℝ}
variable {ι : Type} [Fintype ι] {a : ι → Row L} {q : ι → Vec}
variable {b : ι → ℝ} {ms : Masses ι} {d : ι → ℕ} {A : ℂ → Mat}

theorem product (hA : Entire A) (hb : ∀ i, 0 < b i)
    (hl : ∀ i, ∀ m ∈ ms i, Lower (A 0) (a i) (q i) m (b i))
    (hd : ∀ i, d i ≤ 2*(ms i).length)
    (h₄ : Integrable (factorBound (E:=Vec) a (fun i => 2*(ms i).length - d i)))
    {N : ι → CVec → ℂ} (hN : ∀ i, Differentiable ℂ (N i))
    (hp : ∀ i, ∃ C, 0 ≤ C ∧ ∀ w, ‖N i w‖ ≤ C * (1+‖w‖)^(d i)) (c : ℂ) :
    Controlled (fun z (x : Loops L) => c * ∏ i, N i (point (A z) (q i) (reading (a i) x)) *
      dProdC 0 (ms i) (point (A z) (q i) (reading (a i) x))) := by
  choose C hC hNc using hp
  let B (i : ι) := prices (C i) (growthAt (A 0) (q i)+1) (d i) (ms i) (fun _ => 2*b i)
  let w (i : ι) (z : ℂ) (x : Loops L) := point (A z) (q i) (reading (a i) x)
  refine ⟨_,h₄.const_mul (‖c‖ * ∏ i, B i),?_⟩
  have hv : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i, ‖A z - A 0‖ ≤ margin (b i) (growthAt (A 0) (q i)) :=
    (hA.cont.tendsto 0).eventually (eventually_all.mpr fun i => nearby _ _ (hb i))
  filter_upwards [hv] with z hz
  have hD (i : ι) (x : Loops L) : DifferentiableAt ℂ (dProdC 0 (ms i)) (w i z x) :=
    diff_list 0 _ (fun m hm => ((hl i m hm).near (hb i) (hz i)).ne x)
  refine ⟨continuous_const.mul (continuous_finsetProd _ fun i _ => ?_),fun x => ⟨?_,?_⟩⟩
  · have hw : Continuous (w i z) := point_cont _ _ _
    apply Continuous.mul ((hN i).continuous.comp hw)
    exact continuous_iff_continuousAt.mpr fun x =>
      (hD i x).continuousAt.comp (f:=w i z) hw.continuousAt
  · refine DifferentiableAt.const_mul (DifferentiableAt.fun_finsetProd fun i _ => ?_) c
    have hw : DifferentiableAt ℂ (fun t => w i t x) z := hA.point_diff _ _ z
    exact ((hN i _).comp z hw).mul ((hD i x).comp (f:=fun t => w i t x) (g:=dProdC 0 (ms i)) z hw)
  · simp only [norm_mul,norm_prod,factorBound,mul_assoc,← Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun i _ => by
        rw [← norm_mul]
        exact near_price (hC i) (hNc i) (hd i) (hl i) (hb i) (hz i) x)
      (norm_nonneg _)

end
end QED.PowerCounting.Plane
end
