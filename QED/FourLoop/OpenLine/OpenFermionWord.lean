/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenContract

/-!
# Identify the vertex and propagator matrices including fermion and gauge counterterms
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

def weightAt (i : Fin (n+1)) : ℂ :=
  let R := U (O.ord i)
  match κ (O.ord i) with
  | .gauge => I * R.e
  | .gaugeCt => I * ((R.δ₁ * R.e : ℝ) : ℂ)
  | _ => 1

def twoPoint (k : Fin n → Vec) (i : Fin (n+1)) : Spin :=
  vtxC (U (O.ord i)) .fermionCt 0 (cx (OpenData.prev 0 k i))

def fermion (k : Fin n → Vec) (i : Fin n) : Spin :=
  (-(1 / I)) • slashV (cx (k i)) + ((1 / I) * Q.m) • 1

def openWord (h : Standard C) (k : Fin n → Vec) :=
  active (positions O h) (weightAt O U) (twoPoint O U k) (fermion Q k)

theorem site_eq (h : Standard C) (k : Fin n → Vec) (μ : Fin 4) (r : Fin L → Fin 4)
    (i : Fin (n+1)) :
    weightAt O U i • extend (positions O h) (fun v => gamma (label μ r v)) (twoPoint O U k) i =
    vtxC (U (O.ord i)) (κ (O.ord i)) (O.lab μ r (O.ord i))
      (OpenData.prev 0 (fun j => cx (k j)) i) := by
  have he : OpenData.prev 0 (fun j => cx (k j)) i = cx (OpenData.prev 0 k i) := by
    funext ν
    cases i using Fin.cases <;> simp [OpenData.prev,cx]
  rw [he]
  by_cases hi : ∃ j, positions O h j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [(positions O h).injective.extend_apply]
    have h0 : 0 < (κ (slot O j).1).photonSlots := Nat.zero_lt_of_lt (slot O j).2.isLt
    simp only [weightAt,position,label_eq]
    have h4 := O.hκ (slot O j).1
    generalize κ (slot O j).1 = u at *
    cases u <;> first | rfl | exact (h4 rfl).elim | exact (Nat.not_lt_zero _ h0).elim
  · have hn : ¬ 0 < (κ (O.ord i)).photonSlots := by
      intro he
      obtain ⟨j,hj⟩ := ontoSlot O ⟨O.ord i,⟨0,he⟩⟩
      apply hi
      exact ⟨j,O.ord.injective (by rw [position,hj])⟩
    have hv : κ (O.ord i) = .fermionCt := by
      cases e : κ (O.ord i) <;> first | rfl | rw [e] at hn; exact (hn (by decide)).elim
    rw [extend_apply' _ _ _ hi]
    simp [weightAt,twoPoint,hv,vtxC]

theorem word_spec (h : Standard C) (k : Fin n → Vec) (μ : Fin 4) (r : Fin L → Fin 4) :
    openWord O Q U h k (fun i => gamma (label μ r i)) =
      lineProd n (fun i => vtxC (U (O.ord i)) (κ (O.ord i)) (O.lab μ r (O.ord i))
        (OpenData.prev 0 (fun j => cx (k j)) i)) (fermion Q k) := by
  simp only [openWord,active_eq,site_eq]

theorem word_map (h : Standard C) (hS : IsSpinLift A S T) (k : Fin n → Vec) (μ : Fin 4) :
    S * contract (openWord O Q U h (fun i => A *ᵥ k i)) μ * T =
    vecAct A (contract (openWord O Q U h k)) μ := by
  refine contract_map hS _ _ (active_map hS _ _ _ _ _ _ ?_ ?_) μ
  · intro i
    have he : OpenData.prev 0 (fun i => A *ᵥ k i) i = A *ᵥ (OpenData.prev 0 k i) := by
      cases i using Fin.cases <;> simp [OpenData.prev]
    simp only [twoPoint,vtxC,he,← slash_eq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,hS.mul_slash_mul,Matrix.mul_one,hS.mul_eq_one]
  · intro i
    simp only [fermion,← slash_eq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,hS.mul_slash_mul,Matrix.mul_one,hS.mul_eq_one]

end Shell

end
end QED.OpenCatalogue.Routing
end
