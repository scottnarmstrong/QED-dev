/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.DriveWeight
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Domination for momentum paths admitting a holomorphic lift near the origin
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance
open QED.ChainPilot.Mixed (realize)
variable {L : ℕ} {ι : Type} [Fintype ι]
open scoped Classical

def Near (q : ℝ → Vec) :=
  ∃ u : ℂ → CVec, (∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ u z) ∧ ∀ t : ℝ, u t = cv (q t)

variable {a : ι → Row L} {q : ℝ → ι → Vec} {θ : Shift L}
variable {m δ : ι → ℝ} {ms : Masses ι} {d : ι → ℕ}

theorem near_vec {E : Type} [NormedAddCommGroup E] {k : E → CVec}
    (hk : ContinuousAt k 0) {p : Vec} (he : k 0 = cv p) {δ m : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 (0:E), ‖k z - cv p‖ ≤ room δ m p := by
  have hi := room_pos hδ m p
  have ht : ‖k 0 - cv p‖ < room δ m p := by simpa [he] using hi
  exact ((hk.sub continuousAt_const).norm.eventually_lt continuousAt_const ht).mono
    (fun _ h => h.le)

theorem local_product (hθ : Continuous θ) (hl : ∀ i, ∀ M ∈ ms i, (m i)^2 ≤ M^2)
    (hg : ∀ i, Gap (a i) (q 0 i) θ (m i) (δ i)) (hd : ∀ i, d i ≤ 2*(ms i).length)
    (h₄ : Integrable (factorBound (E:=Vec) a (fun i => 2*(ms i).length - d i)))
    {N : ι → CVec → ℂ} (hN : ∀ i, Differentiable ℂ (N i))
    (hp : ∀ i, ∃ C, 0 ≤ C ∧ ∀ w, ‖N i w‖ ≤ C * (1+‖w‖)^(d i)) (c : ℂ)
    (hq : ∀ i, Near (fun t => q t i)) :
    UniformDisk (fun t x => lineG N a (q t) ms 0 c (bent θ x)) := by
  choose u hu he using hq
  choose C hC hNc using hp
  let B (i : ι) := prices (C i) (growth (m i) (q 0 i)+1) (d i) (ms i) (fun _ => 2*(18/δ i))
  let w (i : ι) (z : ℂ) (x : PowerCounting.Loops L) :=
    lc (a i) (q 0 i) (bent θ x) + (u i z - cv (q 0 i))
  let F (z : ℂ) (x : PowerCounting.Loops L) := c * ∏ i, N i (w i z x) * dProdC 0 (ms i) (w i z x)
  refine ⟨F,⟨_,h₄.const_mul (‖c‖ * ∏ i, B i),?_⟩,?_⟩
  · have hv : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i, ‖u i z - cv (q 0 i)‖ ≤ room (δ i) (m i) (q 0 i) :=
      eventually_all.mpr fun i => near_vec (hu i).self_of_nhds.continuousAt
        (by simpa only [ofReal_zero] using he i 0) (hg i).positive
    filter_upwards [hv,eventually_all.mpr hu] with z hz hz'
    have hD (i : ι) (x : PowerCounting.Loops L) : DifferentiableAt ℂ (dProdC 0 (ms i)) (w i z x) :=
      diff_list 0 _ (fun M hM => (hg i).nearby_ne (hl i M hM) (hz i) x)
    refine ⟨continuous_const.mul (continuous_finsetProd _ fun i _ => ?_),fun x => ⟨?_,?_⟩⟩
    · have hw : Continuous (w i z) :=
        ((PowerCounting.differentiable_lc _ _).continuous.comp (bent_cont hθ)).add continuous_const
      apply Continuous.mul ((hN i).continuous.comp hw)
      exact continuous_iff_continuousAt.mpr fun x =>
        (hD i x).continuousAt.comp (f:=w i z) hw.continuousAt
    · refine DifferentiableAt.const_mul (DifferentiableAt.fun_finsetProd fun i _ => ?_) c
      have hw : DifferentiableAt ℂ (fun v => w i v x) z :=
        (differentiableAt_const _).add ((hz' i).sub_const _)
      exact ((hN i _).comp z hw).mul ((hD i x).comp (f:=fun v => w i v x) (g:=dProdC 0 (ms i)) z hw)
    · simp only [F,norm_mul,norm_prod,factorBound,mul_assoc,← Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun i _ => by
          rw [← norm_mul]
          exact (hg i).nearby_bound (hC i) (hNc i) (hd i) (hl i) (hz i) x)
        (norm_nonneg _)
  · intro t
    funext x
    have hh (i : ι) : w i t x = lc (a i) (q t i) (bent θ x) := by
      unfold w
      rw [he,lc_shift (a i) _ (q 0 i) (q t i)]
    simp only [F,PowerCounting.lineG,hh]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Drive
end
