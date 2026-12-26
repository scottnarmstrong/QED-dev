/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenCompleteBlock

/-!
# The soft projection of a graded open contraction of any positive loop order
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
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound
open SetEFixed (VertexFun EntryLim)
variable {F : Type} [Fintype F] [DecidableEq F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)

def onEntry (P : Params) (Φ : Lepton.Flavors F) (D : Graded.Counterterms F)
    (C : Contraction 1 1 κ) (g : Graded.Grading κ) (ε : ℝ) : VertexFun :=
  fun p' p μ => Matrix.of fun i j => Graded.contractionValue {P with ε:=ε} Φ D C g
    (fun _ => p') (fun _ => p) (fun _ => p'-p) (fun _ => i) (fun _ => j) (fun _ => μ)

namespace Standard
variable (h : Standard C) (d : Fin L ≃ PhotonLine C) (O : OpenData C L)
variable (g : Graded.Grading κ)

def side (i : Fin n) := decide ((O.line i).1.1 < h.x0.1)

theorem route : Route O (external h) (h.side O) :=
  ⟨fun _ => by simp [side,external],fun _ => rfl⟩

include h in
theorem motion : onEntry P Φ D C g =
    Motion.inputs O (Index.physical P Φ) (Levels.localParams P Φ D g) (row d) (external h) := by
  funext ε p' p μ
  ext i j
  simp only [onEntry,Matrix.of_apply,h.value d,Levels.ordered_formula P Φ D O g h,
    Motion.inputs]

def integrand (b : Fin L → ℝ) (x : Fin L → Vec) :=
  Motion.projected O (Index.physical P Φ) (Levels.localParams P Φ D g) (row d) (h.side O)
    (shiftPt I b x)

theorem soft (hl : 0 < L) (ho : O.phot = d) {b : Fin L → ℝ}
    (hb : Safe (Index.physical P Φ) b) :
    Integrable (h.integrand P Φ D d O g b) ∧
    Soft (Φ.mass Φ.openLine) (onEntry P Φ D C g)
      (I ^ L * ∫ x, h.integrand P Φ D d O g b x) := by
  have hd := h.power d O (Index.physical P Φ) (h.side O) ho hl
  have hg := h.open_gap d O (Index.physical P Φ) (h.side O) ho hb
  have hy := Motion.soft (Levels.localParams P Φ D g) (h.route O) hd hg
  rw [h.motion P Φ D d O g]
  exact ⟨hy.2.1,_,Motion.removed _ (h.route O) hd hg,hy.1,hy.2.2⟩

include h in
theorem loop_pos (hn : 0 < n) : 0 < loopCount C := by
  obtain ⟨j,_⟩ := h.covered h.numbering (h.strand ⟨0,hn⟩)
  exact Nat.zero_lt_of_lt j.isLt

end Standard

end
end QED.OpenCatalogue.Routing
end
