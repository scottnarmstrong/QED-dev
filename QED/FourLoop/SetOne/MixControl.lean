/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixMotion

/-!
# One common integrable majorant for each closed loop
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

open QED.TwoLoop QED.ChainProof.SetANest KS Dispersion
open QED.TwoLoop.VPHalfAtAssembly
variable {P : Params} {D : Ct}

open MeasureTheory Filter Topology
open Spectral (Spatial Reduces Vec)
open QED.TwoLoop.NestedVP
variable {d e : ℕ}

open QED.ChainProof.RepsIntBB QED.Integration.ThreeLoop
open QED.TwoLoop.Bridge
open Energy (Mom arg rotate)
noncomputable section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra


variable {X : Type} [NormedAddCommGroup X]


def Weight (M : X → (Fin d → X) → ℝ) [MeasureSpace X] :=
  Continuous (Function.uncurry M) ∧ Profile M 2 ∧ ∀ k q, 0 ≤ M k q

def Controlled (P : Params) (F : Clegs d) : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)],
    Module.finrank ℝ X < 5 → ∀ {Y : Type} (B : Track P Y X)
      {k : Y → X} {q : Y → Fin d → X} {K : Y → Mom} {Q : Y → Fin d → Mom},
    B.rel k K → (∀ i, B.rel (fun j => q j i) (fun j => Q j i)) →
    ∃ M : X → (Fin d → X) → ℝ, Weight M ∧ ∀ j, ‖F (K j) (Q j)‖ ≤ M (k j) (q j)

theorem Weight.scale [MeasureSpace X] {M : X → (Fin d → X) → ℝ} (h : Weight M)
    {c : ℝ} (hc : 0 ≤ c) : Weight (fun k q => c * M k q) := by
  obtain ⟨hf,⟨A,hA,hg⟩,hn⟩ := h
  refine ⟨continuous_const.mul hf,⟨c*A,by positivity,fun k =>
    ⟨(hg k).1.const_mul _,?_⟩⟩,fun _ _ => mul_nonneg hc (hn ..)⟩
  simp only [norm_mul,Real.norm_of_nonneg hc,integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg k).2 hc

theorem Controlled.scale {F : Clegs d} (h : Controlled P F) (c : ℂ) :
    Controlled P (fun k q => c * F k q) := by
  intro X _ _ _ _ _ _ hd Y B k q K Q hk hq
  obtain ⟨M,hM,hB⟩ := h hd B (q:=q) (Q:=Q) hk hq
  refine ⟨_,hM.scale (norm_nonneg c),fun j => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB j) (norm_nonneg c)

theorem double_control (hp : Energy.Regular P) (T : Diagram) (a : Duo) :
    Controlled P (T.doubleC P a) := by
  intro X _ _ _ _ _ _ hd Y B k q K Q hk hq
  have hw : Weight (T.control (X:=X)) :=
    ⟨T.control_cont,(T.control_profile hd).weaken (by norm_num),
      fun k q => sepWeight_pos (-k) k (T.shift k) (q 0,q 1)⟩
  obtain ⟨C,hC,h⟩ := track_four B hp (q:=q) (Q:=Q) hk hq T a
  exact ⟨_,hw.scale hC,h⟩

theorem one_control (hp : Energy.Regular P) (a : Duo) (c : Extra) (s : Bool) :
    Controlled P (oneC P a c s) := by
  intro X _ _ _ _ _ _ hd Y B k q K Q hk hq
  have hw (δ : X → X) (hu : Continuous δ) :
      Weight (fun x (r : Fin 1 → X) => either (δ x) (r 0)) := by
    refine ⟨?_,(either_profile hd δ).weaken (by norm_num),fun x r => either_pos (δ x) (r 0)⟩
    unfold Function.uncurry either
    fun_prop
  cases s
  · obtain ⟨C,hC,h⟩ := track_two B hp (B.neg hk) (hq 0) a c
    exact ⟨_,(hw Neg.neg continuous_neg).scale hC,h⟩
  · obtain ⟨C,hC,h⟩ := track_two B hp hk (hq 0) a c
    exact ⟨_,(hw id continuous_id).scale hC,h⟩

end

end QED.ChainPilot.Mixed
end
