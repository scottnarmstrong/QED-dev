/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.OpenLine.OpenShellValue

/-!
# Multilinearity with inactive positions for the two-point counterterms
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
abbrev LiftMat := Matrix (Fin 4) (Fin 4) ℝ
variable {A : LiftMat} {S T : Spin}

theorem line_add : ∀ (n : ℕ) (E : Fin n → Spin) (G : Fin (n+1) → Spin) (i : Fin (n+1)) (x y : Spin),
    lineProd n (update G i (x+y)) E = lineProd n (update G i x) E + lineProd n (update G i y) E
  | 0, E, G, i, x, y => by simp [lineProd,show i = 0 by omega]
  | n+1, E, G, i, x, y => by
    cases i using Fin.cases with
    | zero => simp [lineProd,Matrix.mul_add]
    | succ i =>
      have ht (M : Spin) : (fun j => update G i.succ M (Fin.succ j)) =
          update (fun j => G (Fin.succ j)) i M := Fin.tail_update_succ _ _ _
      simp only [lineProd,ht,update_of_ne (Fin.succ_ne_zero i).symm,line_add n,
        Matrix.add_mul]

theorem line_smul : ∀ (n : ℕ) (E : Fin n → Spin) (G : Fin (n+1) → Spin) (i : Fin (n+1)) (c : ℂ)
    (x : Spin), lineProd n (update G i (c • x)) E = c • lineProd n (update G i x) E
  | 0, E, G, i, c, x => by simp [lineProd,show i = 0 by omega]
  | n+1, E, G, i, c, x => by
    cases i using Fin.cases with
    | zero => simp [lineProd]
    | succ i =>
      have ht (M : Spin) : (fun j => update G i.succ M (Fin.succ j)) =
          update (fun j => G (Fin.succ j)) i M := Fin.tail_update_succ _ _ _
      simp only [lineProd,ht,update_of_ne (Fin.succ_ne_zero i).symm,line_smul n,
        Matrix.smul_mul]

def lineL (E : Fin n → Spin) : MultilinearMap ℂ (fun _ : Fin (n+1) => Spin) Spin where
  toFun G := lineProd n G E
  map_update_add' {h} G i x y := by
    obtain rfl : h = instDecidableEqFin _ := Subsingleton.elim _ _
    exact line_add _ E G i x y
  map_update_smul' {h} G i c x := by
    obtain rfl : h = instDecidableEqFin _ := Subsingleton.elim _ _
    exact line_smul _ E G i c x

def fixed {ι : Type} (p : ι ↪ Fin (n+1)) (D : Fin (n+1) → Spin)
    (f : MultilinearMap ℂ (fun _ : Fin (n+1) => Spin) Spin) :
    MultilinearMap ℂ (fun _ : ι => Spin) Spin where
  toFun G := f (extend p G D)
  map_update_add' G i x y := by simp only [p.injective.extend_update,MultilinearMap.map_update_add]
  map_update_smul' G i c x := by simp only [p.injective.extend_update,MultilinearMap.map_update_smul]

def active {ι : Type} (p : ι ↪ Fin (n+1)) (w : Fin (n+1) → ℂ) (D : Fin (n+1) → Spin)
    (E : Fin n → Spin) : MultilinearMap ℂ (fun _ : ι => Spin) Spin :=
  fixed p D ((lineL E).compLinearMap (fun i => w i • (LinearMap.id : Spin →ₗ[ℂ] Spin)))

theorem active_eq {ι : Type} (p : ι ↪ Fin (n+1)) (w : Fin (n+1) → ℂ) (D : Fin (n+1) → Spin)
    (E : Fin n → Spin) (G : ι → Spin) :
    active p w D E G = lineProd n (fun i => w i • extend p G D i) E := rfl

theorem line_map (hS : IsSpinLift A S T) : ∀ (n : ℕ) (E : Fin n → Spin) (G : Fin (n+1) → Spin),
    S * lineProd n G E * T =
    lineProd n (fun i => S * G i * T) (fun i => S * E i * T)
  | 0, E, G => rfl
  | n+1, E, G => by simp only [lineProd,hS.mul_mul_mul,line_map hS n]

end Shell

end
end QED.OpenCatalogue.Routing
end
