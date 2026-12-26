/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenMinor
public import QED.ChainProof.SetDWardParamGap
public import QED.ChainProof.SetDWardParamOnShellAlgebra
public import QED.ChainProof.SetDWardParamShiftBound

/-!
# Shifted and physical loop lines, and comparison of their Schur complements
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
open SetDWard QED.Integration.LoopParam
open Matrix
namespace Shell

variable {t : ℕ}
variable (O : OpenData C L) (Q : Params) (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool)
variable (e : Fin (t+1) ≃ Fields n L)

def lines (p' p : Vec) : ProjLines L (Fin (t+1)) :=
  let S := Motion.shifted O Q (row d) side p' p
  ⟨S.row ∘ e,S.q ∘ e,S.c ∘ e,S.M ∘ e⟩

def resting := projLines O Q (row d) side
def sys := lines O Q d side e (restMomentum Q.m) (restMomentum Q.m)
def mu (e : Fin (t+1) ≃ Fields n L) (i : Fin (t+1)) : ℝ := mean n L (e i)
def sign (side : Fin n → Bool) (e : Fin (t+1) ≃ Fields n L) (i : Fin (t+1)) : ℝ :=
  weight side (e i)

theorem same (x : Fin (t+1)) : (sys O Q d side e).q x = (resting O Q d side).q (e x) := by
  simp only [sys,lines,Motion.atRest,Function.comp_apply,resting]

theorem span (ho : O.phot = d) (y : Fin L → ℝ)
    (hy : ∀ i, ∑ s, (sys O Q d side e).α i s * y s = 0) : y = 0 := by
  funext j
  simpa [sys,lines,Motion.shifted,ProjLines.α,projLines,ho,photon_row] using
    hy (e.symm (.inr (j,true)))

theorem real_minor (b : Fields n L → ℤ) (f : Col L → Fin (t+1)) :
    ((sdAugmentRows (sys O Q d side e).α (fun i => (b (e i):ℝ))).submatrix f id).det =
      ((mat O Q d side (e ∘ f) b).det:ℝ) := by
  apply Intervals.cast_det
  intro i c
  rcases c with c|c <;> rfl

theorem monotone (h : Standard C) (ho : O.phot = d)
    {z : Fin (t+1) → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hU : symanzikU (sys O Q d side e).α z ≠ 0) :
    remainder (sys O Q d side e).α z (mu e) ≤
    remainder (sys O Q d side e).α z (sign side e) := by
  refine sd_remainder_le_of_minor_sq _ _ _ _ hz
    (lt_of_le_of_ne (sd_symanzikU_nonneg _ z hz) hU.symm) fun f => ?_
  unfold mu sign
  rw [real_minor,real_minor]
  exact_mod_cast minor O d side h Q ho (e ∘ f)

end Shell

end
end QED.OpenCatalogue.Routing
end
