/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.PowerCounting.FrameSpin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transformation of the frozen Wick vertex including all counterterms
-/

@[expose] public section
open MeasureTheory Filter Topology QED.WickModel QED.ChainProof.SetALinkV
namespace QED.PowerCounting.Frame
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

variable (e a b c d m : ℝ)

def localFactor (k : VertexKind) (p : k ≠ .photonCt → Vec)
    (q : Fin k.photonSlots → Vec) (x : Local k) : ℂ :=
  match k with
  | .gauge => I * e * gamma x.2.2 x.1 x.2.1
  | .gaugeCt => I * ((a * e : ℝ):ℂ) * gamma x.2.2 x.1 x.2.1
  | .fermionCt => -I * twoSpin b ((c * m:ℝ):ℂ) (p (by decide)) x.1 x.2
  | .photonCt => -(I / 2) * ((d * twoPhoton (q ⟨0,by decide⟩) x.1 x.2:ℝ):ℂ)

theorem gauge_prod (f : Fin VertexKind.gauge.photonSlots → ℂ) :
    (∏ i, f i) = f ⟨0,by decide⟩ := Fin.prod_univ_one f

theorem gaugeCt_prod (f : Fin VertexKind.gaugeCt.photonSlots → ℂ) :
    (∏ i, f i) = f ⟨0,by decide⟩ := Fin.prod_univ_one f

theorem fermionCt_prod (f : Fin VertexKind.fermionCt.photonSlots → ℂ) :
    (∏ i, f i) = 1 := Fin.prod_univ_zero f

theorem photonCt_prod (f : Fin VertexKind.photonCt.photonSlots → ℂ) :
    (∏ i, f i) = f ⟨0,by decide⟩ * f ⟨1,by decide⟩ := Fin.prod_univ_two f

theorem local_action (h : IsSpinLift M S T) (k : VertexKind) (p : k ≠ .photonCt → Vec)
    (q : Fin k.photonSlots → Vec) (x : Local k) :
    localFactor e a b c d m k (fun i => M *ᵥ p i) (fun i => M *ᵥ q i) x =
      ∑ y, unitKernel M S T k x y * localFactor e a b c d m k p q y := by
  cases k <;> simp only [Local,Fintype.sum_prod_type,unitKernel,
    row,col,vec,gauge_prod,gaugeCt_prod,fermionCt_prod,photonCt_prod,one_mul,mul_one,
    localFactor,ne_eq,reduceCtorEq,not_false_eq_true,not_true_eq_false,dite_true,dite_false]
  · exact gauge h _ _ _ _
  · exact gauge h _ _ _ _
  · exact fermion h _ _ _ _ _ _
  · exact photonCt h _ _ _ _ _

theorem read_gauge (k : VertexKind) (p : k ≠ .photonCt → Vec)
    (q : Fin k.photonSlots → Vec) (u v : k ≠ .photonCt → Idx) (w : Fin k.photonSlots → Idx) (h : k = .gauge) :
    localFactor e a b c d m k p q (gather k u v w) =
    I * e * gamma (w ⟨0,by simp [h,VertexKind.photonSlots]⟩)
          (u (by simp [h])) (v (by simp [h])) := by
  subst k
  rfl

theorem read_gaugeCt (k : VertexKind) (p : k ≠ .photonCt → Vec)
    (q : Fin k.photonSlots → Vec) (u v : k ≠ .photonCt → Idx) (w : Fin k.photonSlots → Idx) (h : k = .gaugeCt) :
    localFactor e a b c d m k p q (gather k u v w) =
    I * ((a * e:ℝ):ℂ) * gamma (w ⟨0,by simp [h,VertexKind.photonSlots]⟩)
          (u (by simp [h])) (v (by simp [h])) := by
  subst k
  rfl

theorem read_fermionCt (k : VertexKind) (p : k ≠ .photonCt → Vec)
    (q : Fin k.photonSlots → Vec) (u v : k ≠ .photonCt → Idx) (w : Fin k.photonSlots → Idx) (h : k = .fermionCt) :
    localFactor e a b c d m k p q (gather k u v w) =
    -I * twoSpin b ((c * m:ℝ):ℂ) (p (by simp [h]))
          (u (by simp [h])) (v (by simp [h])) := by
  subst k
  rfl

theorem read_photonCt (k : VertexKind) (p : k ≠ .photonCt → Vec)
    (q : Fin k.photonSlots → Vec) (u v : k ≠ .photonCt → Idx) (w : Fin k.photonSlots → Idx) (h : k = .photonCt) :
    localFactor e a b c d m k p q (gather k u v w) =
    -(I / 2) * ((d * twoPhoton (q ⟨0,by simp [h,VertexKind.photonSlots]⟩)
          (w ⟨0,by simp [h,VertexKind.photonSlots]⟩)
          (w ⟨1,by simp [h,VertexKind.photonSlots]⟩):ℝ):ℂ) := by
  subst k
  rfl

variable (p : FermionVertex κ → Vec) (q : PhotonSlot κ → Vec)

def here (t : Fin N) :=
  localFactor e a b c d m (κ t) (fun h => p ⟨t,h⟩) (fun i => q ⟨t,i⟩)

theorem local_eq (x : Index κ) (t : Fin N) :
    Wick.vertexFactor e a b c d m x.1 x.2.1 x.2.2 p q t =
      here e a b c d m p q t (atVertex x t) := by
  unfold Wick.vertexFactor here atVertex
  split <;> rename_i h
  · rw [read_gauge _ _ _ _ _ _ _ _ _ _ _ _ h]
  · rw [read_gaugeCt _ _ _ _ _ _ _ _ _ _ _ _ h]
  · rw [read_fermionCt _ _ _ _ _ _ _ _ _ _ _ _ h]
    rfl
  · rw [read_photonCt _ _ _ _ _ _ _ _ _ _ _ _ h]
    rfl

end
end QED.PowerCounting.Frame
end
