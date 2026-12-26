/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixFub

/-!
# Two independent inner integrations against a common outer momentum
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

variable {X Y Z L : Type} [NormedAddCommGroup X]
    [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    [MeasureSpace Y] [SigmaFinite (volume : Measure Y)]
    [MeasureSpace Z] [SigmaFinite (volume : Measure Z)]
    [RCLike L]

def Growth (F : X → L) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ a

def Profile (F : X → Y → L) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    Integrable (F x) ∧ (∫ y, ‖F x y‖) ≤ C * (1 + ‖x‖) ^ a

variable {a b c : ℝ} {O : X → L} {F : X → Y → L} {G : X → Z → L}

omit [MeasureSpace X] [SigmaFinite (volume : Measure X)] in
theorem Growth.weaken (h : Growth O a) (ha : a ≤ b) : Growth O b := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun x => (h x).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg _)) ha) hC)⟩

omit [MeasureSpace X] [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)] in
theorem Profile.weaken (h : Profile F a) (ha : a ≤ b) : Profile F b := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun x => ⟨(h x).1, (h x).2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg _)) ha) hC)⟩⟩

omit [SigmaFinite (volume : Measure X)] in
theorem profile_product (ho : Growth O a) (hf : Profile F b) (hg : Profile G c)
    (hi : Integrable (fun x : X => (1 + ‖x‖) ^ (a+b+c)))
    (hm : AEStronglyMeasurable fun p : X × Y × Z => O p.1 * F p.1 p.2.1 * G p.1 p.2.2) :
    Integrable fun p : X × Y × Z => O p.1 * F p.1 p.2.1 * G p.1 p.2.2 := by
  obtain ⟨A,hA,hO⟩ := ho
  obtain ⟨B,hB,hF⟩ := hf
  obtain ⟨C,hC,hG⟩ := hg
  rw [Measure.volume_eq_prod] at hm ⊢
  rw [integrable_prod_iff hm]
  refine ⟨.of_forall fun x => ((hF x).1.const_mul (O x)).mul_prod (hG x).1,?_⟩
  refine (hi.const_mul (A*B*C)).mono' hm.norm.integral_prod_right' (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [norm_mul]
  change (∫ p : Y × Z, ‖O x‖ * ‖F x p.1‖ * ‖G x p.2‖ ∂volume.prod volume) ≤ _
  rw [integral_prod_mul (fun y => ‖O x‖ * ‖F x y‖) (fun z => ‖G x z‖),integral_const_mul]
  have h₁ : 0 ≤ ∫ y, ‖F x y‖ := integral_nonneg fun _ => norm_nonneg _
  have h₂ : 0 ≤ ∫ z, ‖G x z‖ := integral_nonneg fun _ => norm_nonneg _
  have h := mul_le_mul (mul_le_mul (hO x) (hF x).2 h₁ (by positivity)) (hG x).2 h₂ (by positivity)
  refine h.trans_eq ?_
  rw [Real.rpow_add (by positivity),Real.rpow_add (by positivity)]
  ring

end

end QED.ChainPilot.Mixed
end
