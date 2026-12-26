/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenFermionWord

/-!
# Covariance of the full polynomial on real loop momenta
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
open Matrix SetDWard SetALinkV
open QED.Integration.LoopParam QED.Integration.LoopWick
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)

namespace Shell
open QED.Algebra.DiracTrace (slashV)
open QED.ThreeLoopD.SetDTrace
open SetEThree (Grows)
variable {κ : Fin (n+1) → Wick.VertexKind} {C : Contraction 1 1 κ}
open QED.TwoLoop.LoopBound

open QED.Dirac QED.TwoLoop.LimitCovariance
open Function
variable {A : LiftMat} {S T : Spin}

variable (O : OpenData C L) (Q : Params) (U : Fin (n+1) → Params)

open SetEFixed (VertexFun EntryLim)
variable {t : ℕ} (d : Fin L ≃ PhotonLine C) (side : Fin n → Bool)
variable (e : Fin (t+1) ≃ Fields n L)

def scalar : ℂ :=
  (((2 * Real.pi) ^ (4 * L) : ℝ) : ℂ)⁻¹ *
    (∏ _c : Fin L, (1 / I) * ((Q.Λ : ℂ) ^ 2 - (Q.mγ : ℂ) ^ 2))

def momenta (p' p : Vec) (k : Fin L → Vec) (i : Fin n) : Vec :=
  rowv (row d (.inl (O.line i))) k + if side i then p' else p

theorem at_loop (p' p : Vec) (k : Fin L → Vec) (i : Fin n) :
    (Motion.shifted O Q (row d) side p' p).qx 0 0 (fun j => cx (k j)) (.inl i) =
      cx (momenta O d side p' p k i) := by
  funext ν
  simp [Motion.shifted,ProjLines.qx,projLines,cx,momenta,rowv]

theorem evaluated (h : Standard C) (p' p : Vec) (k : Fin L → Vec) (μ : Fin 4) :
    Matrix.of (fun i j => loopParamEval (P O Q U d side p' p μ i j) k) =
      scalar (L:=L) Q • contract (openWord O Q U h (momenta O d side p' p k)) μ := by
  ext i j
  have he : loopParamEval (P O Q U d side p' p μ i j) k =
    Motion.poly O Q U (Motion.shifted O Q (row d) side p' p) 0 μ i j 0 (fun i => cx (k i)) :=
      evaluate O Q U (Motion.shifted O Q (row d) side p' p) μ i j (fun i => cx (k i))
  simp only [Matrix.of_apply,he,Motion.poly,at_loop,scalar,contract,word_spec,
    Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  rfl

theorem map_momenta (p' p : Vec) (k : Fin L → Vec) :
    momenta O d side (A *ᵥ p') (A *ᵥ p) (fun s => A *ᵥ k s) =
    fun i => A *ᵥ momenta O d side p' p k i := by
  funext i
  simp only [momenta,rowv,Matrix.mulVec_add,Matrix.mulVec_sum,Matrix.mulVec_smul]
  split <;> rfl

theorem map_offset (p' p : Vec) :
    offset side e (A *ᵥ p') (A *ᵥ p) = fun i => A *ᵥ offset side e p' p i := by
  funext i
  unfold offset
  rcases e i with j|j
  · cases hs : side j <;> simp [hs]
  · simp

theorem poly_map (h : Standard C) (hS : IsSpinLift A S T) (p' p : Vec)
    (μ : Fin 4) (k : Fin L → Vec) :
    S * Matrix.of (fun i j => loopParamEval (P O Q U d side (A *ᵥ p') (A *ᵥ p) μ i j)
      fun s => A *ᵥ k s) * T =
    vecAct A (fun ν => Matrix.of fun i j => loopParamEval (P O Q U d side p' p ν i j) k) μ := by
  simp only [evaluated O Q U d side h,map_momenta,Matrix.mul_smul,Matrix.smul_mul,word_map _ _ _ h hS]
  exact (SetEFixed.vecAct_smul _ _ _ _).symm

end Shell

end
end QED.OpenCatalogue.Routing
end
