/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.BendSmooth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A product of affine line factors has a dominated formula at zero prescription
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting
noncomputable section
open Complex QED.ChainProof.RepsIntBB QED.GradedProof.X0 QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance QED.TwoLoop
open scoped Classical
variable {L : ℕ}
variable {ι : Type} [Fintype ι] {a : ι → Row L} {q : ι → Vec} {θ : Shift L}
variable {m δ : ι → ℝ} {ms : Masses ι} {d : ι → ℕ}

theorem controlled (hθ : Continuous θ) (hl : ∀ i, ∀ M ∈ ms i, (m i)^2 ≤ M^2)
    (hg : ∀ i, Gap (a i) (q i) θ (m i) (δ i)) (hd : ∀ i, d i ≤ 2*(ms i).length)
    (h₁ : Integrable (factorBound (E:=ℝ) a (fun i => 2*(ms i).length - d i)))
    (h₄ : Integrable (factorBound (E:=Vec) a (fun i => 2*(ms i).length - d i)))
    {N : ι → CVec → ℂ} (hN : ∀ i, Differentiable ℂ (N i))
    (hp : ∀ i, ∃ C, 0 ≤ C ∧ ∀ w, ‖N i w‖ ≤ C * (1+‖w‖)^(d i)) (c : ℂ) :
    Passage (fun ε x => lineG N a q ms ε c (fun i => cv (x i)))
      (fun ε x => lineG N a q ms ε c (bent θ x)) := by
  choose C hC hNc using hp
  let A (i : ι) := prices (C i) (7+|m i|+3*‖Fin.tail (q i)‖) (d i) (ms i) (fun _ => 18/δ i)
  let g := fun x => (‖c‖ * ∏ i, A i) * factorBound (E:=Vec) a (fun i => 2*(ms i).length - d i) x
  have hgi : Integrable g := h₄.const_mul _
  have hgb (ε : ℝ) (hε : 0 ≤ ε) (x : Loops L) : ‖lineG N a q ms ε c (bent θ x)‖ ≤ g x :=
    norm_lineG_le a q ms ε c _ A _ fun i => (hg i).final (hC i) (hNc i) (hd i) (hl i) hε x
  have hgc (ε : ℝ) (hε : 0 ≤ ε) : Continuous fun x => lineG N a q ms ε c (bent θ x) :=
    continuous_iff_continuousAt.mpr fun x => ContinuousAt.comp (f:=bent θ)
      (diff_product hN c (fun i M hM => (hg i).final_ne (hl i M hM) hε x)).continuousAt
      (bent_cont hθ).continuousAt
  refine ⟨⟨g,hgi,hgb⟩,hgc,fun x => ?_,fun ε hε => ?_⟩
  · exact (prescription_point N c (fun i M hM =>
      (hg i).final_ne (hl i M hM) le_rfl x)).tendsto.mono_left nhdsWithin_le_nhds
  · refine deform θ _ (fun v τ z hz => diff_product hN c
      (fun i M hM => (hg i).rect (hl i M hM) hε v τ hz)) h₁ (fun v => ?_)
      (hgi.mono' (hgc ε hε.le).aestronglyMeasurable (ae_of_all _ (hgb ε hε.le)))
    choose K hK using fun i => (hg i).inner (hC i) (hNc i) (hd i) (hl i) hε v
    exact ⟨‖c‖ * ∏ i, K i, fun z hz τ =>
      norm_lineG_le a q ms ε c _ K _ fun i => hK i z hz τ⟩

def extension {d : ℕ} {N : Vec → ℂ} (h : AffPoly d N) :=
  Classical.choose (QED.ChainProof.SetALinkV.AffPoly.exists_cx h)

theorem extension_spec {d : ℕ} {N : Vec → ℂ} (h : AffPoly d N) :
    (∀ k, extension h (cv k) = N k) ∧ Differentiable ℂ (extension h) ∧
      ∃ C, 0 ≤ C ∧ ∀ w, ‖extension h w‖ ≤ C * (1 + ‖w‖)^d :=
  Classical.choose_spec (QED.ChainProof.SetALinkV.AffPoly.exists_cx h)

end
end QED.PowerCounting
end
