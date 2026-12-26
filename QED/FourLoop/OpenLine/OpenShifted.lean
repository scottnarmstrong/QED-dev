/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenProjection
public import QED.FourLoop.OpenLine.OpenSoft
import QED.ChainProof.SetECtProjClass

/-!
# The fixed-regulator projection for each of the 518 original integrals
-/

@[expose] public section

open QED.WickModel QED.ChainProof.Enum QED.ChainProof.SetCLink
open QED.TwoLoop.Relabel QED.TwoLoop.Routing QED.ChainProof
open QED.ChainProof.SetECtLine QED.ChainProof.SetECtNumLink
open QED.ChainProof.SetELink QED.ChainProof.SetEEnum
open scoped QED.TwoLoop.Enumeration Real

namespace QED.OpenCatalogue.Routing
noncomputable section
open Complex QED.TwoLoop
variable {N L n : ℕ}
open SetECtProj MeasureTheory Filter Topology
open PauliZero (restMomentum)
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.TwoLoop.Insertion (photonScalar)
open Families OpenPilot OpenPilot.Examples
variable {R : RepC 9} {a : Index}
open SetEFixed (VertexFun EntryLim)
open JointIntegralInvariance (matrixAct matrixAct_apply)

namespace Index
def prescribed (a : Index) (Q : Params) (ε : ℝ) : VertexFun := fun p' p μ =>
  Matrix.of fun i j => a.value {Q with ε:=ε} p' p μ i j

def after (a : Index) (Q : Params) : VertexFun := Motion.limit (a.prescribed Q)

def unscaled (a : Index) (Q : Params) (ℓ : Fin 4 → Vec) :=
  factor 4 * (∏ j, (1/I) * photonScalar Q.mγ Q.Λ 0 (Q.m • ℓ j)) *
    (spinUnit Q * (a.denom ℓ)⁻¹ * a.numerator ℓ)
end Index

theorem id_act (ℓ : Fin L → Vec) :
    matrixAct Vec (1 : Matrix (Fin L) (Fin L) ℤ) ℓ = ℓ := by
  funext i
  simp [matrixAct_apply,Matrix.one_apply]

theorem id_scaled (Q : Params) (β : Fin L → ℝ) :
    (fun s => Q.m * ∑ r, ((1 : Matrix (Fin L) (Fin L) ℤ) s r:ℝ) * β r) =
      fun s => Q.m * β s := by
  funext i
  simp [Matrix.one_apply]

namespace Match
variable (m : Match R a)
include m

theorem motion (Q : Params) :
    a.prescribed Q = Motion.inputs m.data Q (fun _ => Q) (row m.labels) (external m.std) := by
  funext ε p' p μ
  simp only [Index.prescribed,Index.value,Motion.inputs,← Motion.uniform,m.matrix]

theorem route : Route m.data (external m.std) a.side := ⟨m.side_el,fun _ => rfl⟩

theorem regular (Q : Params) (ℓ : Fin 4 → Vec)
    (h : ∀ x, (projLines m.data Q (row m.labels) a.side).den 0 0 0
        (fun s => cx (Q.m • ℓ s)) x ≠ 0) : a.regular ℓ := by
  intro i
  have hi := h (.inl i)
  rw [den_electron,← m.el_q] at hi
  exact right_ne_zero_of_mul hi

theorem along (Q : Params) {β : Fin 4 → ℝ} (hb : Safe Q (fun j => Q.m * β j)) :
    (∀ᶠ x : Vec × Vec in 𝓝 (restMomentum Q.m,restMomentum Q.m),
      EntryLim (a.prescribed Q) x.1 x.2 (a.after Q x.1 x.2)) ∧
    Motion.Differentiated Q.m (a.after Q) ∧
    ContourValue β (a.unscaled Q) (((Q.m:ℂ)^16)⁻¹ * linkProj Q.m (a.after Q)) := by
  have hd := m.std.power m.labels m.data Q a.side rfl (by decide)
  have hg := m.std.open_gap m.labels m.data Q a.side rfl hb
  have hX : ∀ ε : ℝ, 0 < ε → ∀ p' p μ i j,
      a.prescribed Q ε p' p μ i j = jointEnergyFirstIntegral 4 fun ℓ =>
        linkIntegrand { Q with ε := ε } R.rep (row m.labels) (external m.std) ℓ p' p μ i j := by
    intro ε _ p' p μ i j
    simp only [m.matrix,Index.prescribed,Matrix.of_apply,Index.value]
  have hA : ∀ᶠ x : Vec × Vec in 𝓝 (restMomentum Q.m,restMomentum Q.m),
      EntryLim (a.prescribed Q) x.1 x.2 (a.after Q x.1 x.2) := by
    rw [Index.after,m.motion]
    exact Motion.removed _ m.route hd hg
  refine ⟨hA,?_,?_⟩
  · rw [Index.after,m.motion]
    exact (Motion.soft _ m.route hd hg).1
  · have hn (j : Fin 4) : β j ≠ 0 := fun he => by
      have hh := hb.down j
      simp [he] at hh
    refine contourValue_graph m.route hb.mass hd (N:=1) (by simp) hn ?_ hX hA ?_
    · rw [id_scaled]
      exact hg
    · intro k _ hk
      rw [id_act] at hk ⊢
      rw [m.matrix]
      exact m.project_eq {Q with ε:=0} k hb.mass.ne' rfl (m.regular Q k hk)

end Match

end
end QED.OpenCatalogue.Routing
end
