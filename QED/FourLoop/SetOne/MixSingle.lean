/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixGrowth

/-!
# Outer time with one remaining spatial integration
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.GradedProof.VP2 QED.ChainProof
open scoped QED.TwoLoop.Enumeration
namespace QED.ChainPilot.Mixed

variable {N : ℕ} {κ κ' : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}

variable {A B : Piece} {X : Data C A B} {gr : Graded.Grading κ}

open QED.Graded OrderNine

open Complex QED.Dirac QED.OneLoop QED.TwoLoop.Insertion
open scoped Real

open QED.TwoLoop
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

noncomputable section

variable {Y : Type} [MeasureSpace Y] [SigmaFinite (volume : Measure Y)]
    {O U : ℝ → ℂ} {a b : ℝ}

theorem Growth.mul (ho : Growth O a) (hu : Growth U b) :
    Growth (fun s => O s * U s) (a+b) := by
  obtain ⟨A,hA,hO⟩ := ho
  obtain ⟨B,hB,hU⟩ := hu
  refine ⟨A*B,by positivity, fun s => ?_⟩
  rw [norm_mul,Real.rpow_add (by positivity)]
  exact (mul_le_mul (hO s) (hU s) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem Growth.const (x : ℂ) : Growth (fun _ : ℝ => x) 0 :=
  ⟨‖x‖,norm_nonneg _,by simp⟩

open QED.TwoLoop.NestedVPFubiniBound

theorem of_decay {n : ℤ} (h : DecaysLike O n) (hr : -(n : ℝ) ≤ a) : Growth O a := by
  refine Growth.weaken (a:=-(n:ℝ)) ?_ hr
  obtain ⟨C,hC⟩ := h
  refine ⟨C,DecaysLike.const_nonneg hC,fun x => ?_⟩
  rw [Real.norm_eq_abs,← Int.cast_neg,Real.rpow_intCast]
  exact hC x

def Smooth (F : ℝ → Y → ℂ) : Prop :=
  StronglyMeasurable fun p : ℝ × Y => F p.1 p.2

variable {F : ℝ → Y → ℂ}

omit [SigmaFinite (volume : Measure Y)] in
theorem Smooth.eval (h : Smooth F) (y : Y) : StronglyMeasurable (fun x => F x y) :=
  h.comp_measurable (measurable_id.prodMk measurable_const)

theorem Smooth.int (h : Smooth F) : StronglyMeasurable (fun x => ∫ y, F x y) :=
  h.integral_prod_right'

theorem profile_time (hO : Growth O (-10)) (hF : Profile F (17/2))
    (mO : StronglyMeasurable O) (mF : Smooth F) :
    Integrable fun p : ℝ × Y => O p.1 * F p.1 p.2 := by
  have hm : StronglyMeasurable (fun p : ℝ × Y => O p.1 * F p.1 p.2) :=
    (mO.comp_measurable measurable_fst).mul mF
  obtain ⟨A,hA,hO⟩ := hO
  obtain ⟨B,hB,hF⟩ := hF
  rw [Measure.volume_eq_prod,integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨.of_forall fun t => (hF t).1.const_mul (O t),?_⟩
  have hi := integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=3/2) (by simp; norm_num)
  refine (hi.const_mul (A*B)).mono' hm.norm.integral_prod_right'.aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul]
  rw [integral_const_mul]
  refine (mul_le_mul (hO x) (hF x).2 (integral_nonneg fun _ => norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show -(3/2:ℝ) = -10+(17/2:ℝ) by norm_num,Real.rpow_add (by positivity)]
  ring

end

end QED.ChainPilot.Mixed
end
