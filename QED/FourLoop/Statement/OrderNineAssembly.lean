/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.OrderNineBlocks
import QED.Algebra.FormFactorProjector

/-!
# From independent blocks to the unique enclosed coefficient

The hypotheses exhibit the three remaining physical obligations.
Numerical work concerns only the individual integrals and the final budget.
-/

@[expose] public section
open Filter Topology QFT
open QED.WickModel (Params)
namespace QED.OrderNine

theorem Block.total_of_split {Y : Amplitude} {A : ℝ} (h : Block Y A) (s : Split Y) :
    Block total A := by
  intro P he hm η hη
  apply Small.zip (h P he hm η hη) (s P he hm)
  rintro X D p' p ⟨V,F,hV,hF,hA⟩ hs
  refine ⟨V,F,fun μ i j => (hV μ i j).congr' ?_,hF,hA⟩
  filter_upwards [hs] with ε hε
  rw [hε]

theorem Block.target {A : ℝ} (h : Block total A) (hD : Available) : Target A := by
  intro P he hm η hη
  rw [add_zero]
  change Cutoffs P (fun X => control X _)
  apply Cutoffs.zip (hD P he hm) (h P he hm η hη)
  intro X he' hm' av hX
  refine ⟨av,fun D hd => ?_⟩
  obtain ⟨Q,hQ,hs⟩ := hX D hd
  refine ⟨Q,hQ,fun p' p hp => ?_⟩
  obtain ⟨V,F,hV,hF,hA⟩ := hs p' p hp
  refine ⟨⟨V,hV⟩,fun W hW => ?_⟩
  have hw : W = V := by
    funext μ
    exact Matrix.ext fun i j => tendsto_nhds_unique (hW μ i j) (hV μ i j)
  subst W
  refine ⟨⟨F,hF⟩,fun G hG => ?_⟩
  have proj := @OneLoop.eq_formFactorProj_of_isFormFactorPair X.e X.m
    (he'.trans_ne he) (hm'.trans_ne hm.ne') p' p hp.1 hp.2.1 hp.2.2.2.2.1 V
  rw [(proj hG).trans (proj hF).symm]
  exact hA

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A finite list of blocks can use different cutoffs and transfer thresholds. -/
theorem assemble {Y : κ → Amplitude} {A : κ → ℝ} (ren : Available) (split : Split (∑ k, Y k))
    (phys : ∀ k, Block (Y k) (A k)) : Target (∑ k, A k) :=
  ((Block.sum .univ Y A (fun i _ => phys i)).total_of_split split).target ren

/-- Conditional end-to-end interface. No equality with the proposed numerical
output is an input. A constant term can use the integral value 1. -/
theorem from_blocks {Y : κ → Amplitude} {value : ι → ℝ} {w : κ → ι → ℚ} {b : ι → Ball}
    {out : Ball} {width : ℚ}
    (ren : Available) (split : Split (∑ k, Y k))
    (phys : ∀ k, Block (Y k) (Ball.eval (w k) value))
    (num : ∀ i, (b i).Covers (value i))
    (cost : (Ball.combine (Ball.collect w) b).accepts out = true)
    (tight : 2 * out.rad ≤ width) :
    Enclosed (out.mid-out.rad) (out.mid+out.rad) width :=
  release (assemble ren split phys) num cost tight

end QED.OrderNine
end
