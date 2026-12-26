/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.JointLocal
public import QED.FourLoop.PowerCounting.DiskProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A subtracted product with several complex parameters
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Joint
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}

variable {r : ℕ}

variable {ι : Type} [Fintype ι] {a : ι → Row L} {q : Data r → ι → Vec} {θ : Shift L}
variable {m δ : ι → ℝ} {ms : Masses ι} {d : ι → ℕ}

omit [Fintype ι] in
theorem differentiate_product {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {f : ι → Z → ℂ} {z : Z} {s : Finset ι} (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.prod_insert hi]
    exact h.1.mul (ih h.2)

theorem on_product (hθ : Continuous θ) (hl : ∀ i, ∀ M ∈ ms i, (m i)^2 ≤ M^2)
    (hg : ∀ i, Gap (a i) (q 0 i) θ (m i) (δ i)) (hd : ∀ i, d i ≤ 2*(ms i).length)
    (h₄ : Integrable (factorBound (E:=Vec) a (fun i => 2*(ms i).length - d i)))
    {N : ι → CVec → ℂ} (hN : ∀ i, Differentiable ℂ (N i))
    (hp : ∀ i, ∃ C, 0 ≤ C ∧ ∀ w, ‖N i w‖ ≤ C * (1+‖w‖)^(d i)) (c : ℂ)
    (hq : ∀ i, Lift (fun t => cv (q t i))) :
    LocalLift (fun t x => lineG N a (q t) ms 0 c (bent θ x)) := by
  choose u hu he using hq
  choose C hC hNc using hp
  let B (i : ι) := prices (C i) (growth (m i) (q 0 i)+1) (d i) (ms i) (fun _ => 2*(18/δ i))
  let w (i : ι) (z : Plane r) (x : Loops L) :=
    lc (a i) (q 0 i) (bent θ x) + (u i z - cv (q 0 i))
  let F (z : Plane r) (x : Loops L) := c * ∏ i, N i (w i z x) * dProdC 0 (ms i) (w i z x)
  refine ⟨F,⟨_,h₄.const_mul (‖c‖ * ∏ i, B i),?_⟩,?_⟩
  · have hv : ∀ᶠ z in 𝓝 (0:Plane r), ∀ i, ‖u i z - cv (q 0 i)‖ ≤ room (δ i) (m i) (q 0 i) :=
      eventually_all.mpr fun i => close_vec (hu i).continuous
        (by simpa only [into_zero] using he i 0) (hg i).positive
    filter_upwards [hv] with z hz
    have hD (i : ι) (x : Loops L) : DifferentiableAt ℂ (dProdC 0 (ms i)) (w i z x) :=
      diff_list 0 _ (fun M hM => (hg i).nearby_ne (hl i M hM) (hz i) x)
    refine ⟨continuous_const.mul (continuous_finsetProd _ fun i _ => ?_),fun x => ⟨?_,?_⟩⟩
    · have hw : Continuous (w i z) :=
        ((differentiable_lc _ _).continuous.comp (bent_cont hθ)).add continuous_const
      apply Continuous.mul ((hN i).continuous.comp hw)
      exact continuous_iff_continuousAt.mpr fun x =>
        (hD i x).continuousAt.comp (f:=w i z) hw.continuousAt
    · refine DifferentiableAt.const_mul (differentiate_product fun i _ => ?_) c
      have hw : DifferentiableAt ℂ (fun v => w i v x) z :=
        (differentiableAt_const _).add ((hu i z).sub_const _)
      exact ((hN i _).comp z hw).mul ((hD i x).comp (f:=fun v => w i v x) (g:=dProdC 0 (ms i)) z hw)
    · simp only [F,norm_mul,norm_prod,factorBound,mul_assoc,← Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun i _ => by
          rw [← norm_mul]
          exact (hg i).nearby_bound (hC i) (hNc i) (hd i) (hl i) (hz i) x)
        (norm_nonneg _)
  · apply Eventually.of_forall
    intro t
    funext x
    have hh (i : ι) : w i (into t) x = lc (a i) (q t i) (bent θ x) := by
      unfold w
      rw [he,lc_shift (a i) _ (q 0 i) (q t i)]
    simp only [F,lineG,hh]

end
end QED.PowerCounting.Joint
end
