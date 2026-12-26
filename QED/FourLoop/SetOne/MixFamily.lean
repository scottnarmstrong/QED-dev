/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixDominating

/-!
# Differentiability and integrability along a common rotation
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


variable {Y : Type} {u s : ℝ}


variable {O : Mom → ℂ} {F : Clegs d} {G : Clegs e}

variable (ho : Outer O u) (hf : Local P F) (hg : Local P G)
include ho hf hg


theorem combined_diff {z : ℂ} (hz : z ∈ rotRect u) (k : Fin (d+e+1) → Vec) :
    DifferentiableAt ℂ (combined O F G) (tilt z ∘ k) := by
  let p (x : Fin (d+e+1) → Mom) := x 0
  let a (x : Fin (d+e+1) → Mom) := (x 0,qa (d:=d) (e:=e) x)
  let b (x : Fin (d+e+1) → Mom) := (x 0,qb (d:=d) (e:=e) x)
  have h (i : Fin (d+e+1)) : DifferentiableAt ℂ
      (fun y : Fin (d+e+1) → Mom => y i) (tilt z ∘ k) :=
    differentiableAt_pi.mp differentiableAt_id i
  have ha : DifferentiableAt ℂ a (tilt z ∘ k) :=
    (h 0).prodMk (differentiableAt_pi.mpr fun i => h (i.castAdd e).succ)
  have hb : DifferentiableAt ℂ b (tilt z ∘ k) :=
    (h 0).prodMk (differentiableAt_pi.mpr fun i => h (i.natAdd d).succ)
  have hA : DifferentiableAt ℂ (Function.uncurry F) (a (tilt z ∘ k)) :=
    hf.diff hz (k 0) (qa k)
  have hB : DifferentiableAt ℂ (Function.uncurry G) (b (tilt z ∘ k)) :=
    hg.diff hz (k 0) (qb k)
  exact (((ho.diff hz (k 0)).comp (f:=p) _ (h 0)).mul (hA.comp _ ha)).mul (hB.comp _ hb)

theorem combined_cont {z : ℂ} (hz : z ∈ rotRect u) :
    Continuous fun k => combined O F G (tilt z ∘ k) := by
  have hc : Continuous (fun k : Fin (d+e+1) → Vec => tilt z ∘ k) :=
    continuous_pi fun i => (tilt_cont z).comp (continuous_apply i)
  exact continuous_iff_continuousAt.mpr fun k =>
    (combined_diff ho hf hg hz k).continuousAt.comp (hc.continuousAt (x:=k))

theorem combined_rect (he : 0 < P.ε) (hu : u ≤ 1) (v : Fin (d+e+1) → Spatial) :
    ∃ W : (Fin (d+e+1) → ℝ) → ℝ, Integrable W ∧
      ∀ z ∈ rotRect u, ∀ τ, ‖combined O F G (rotate z τ v)‖ ≤ W τ := by
  obtain ⟨C,hC,h⟩ := ho.rect (v 0)
  let J := (rotRect u) × (Fin (d+e+1) → ℝ)
  let B := rectangle (Y:=J) he hu (z:=fun j => j.1.1) (fun j => j.1.2)
  let y (j : J) := rotate j.1.1 j.2 v
  obtain ⟨W,hw,hb⟩ := complete_bound (by simp) B hf.bound hg.bound (x:=Prod.snd)
    (y:=y) (O:=O) (fun i => ⟨v i,fun _ => rfl⟩) hC (fun j => h j.1.1 j.1.2 (j.2 0))
  exact ⟨W,hw,fun z hz τ => hb (⟨z,hz⟩,τ)⟩

theorem combined_rot (he : 0 < P.ε) (hu : u ≤ 1) (hs : 0 < s) (hsu : s < u) :
    Integrable fun k => combined O F G (tilt (1+s*I) ∘ k) := by
  obtain ⟨C,hC,h⟩ := ho.rot s hs hsu
  let B := tilted (Fin (d+e+1) → Vec) he hs (hsu.le.trans hu)
  obtain ⟨W,hw,hb⟩ := complete_bound (by simp [Vec]) B hf.bound hg.bound (x:=id)
    (y:=fun k => tilt (1+s*I) ∘ k) (O:=O) (fun _ _ => rfl) hC (fun k => h (k 0))
  exact hw.mono' (combined_cont ho hf hg (one_add_mem_rotRect hs.le hsu.le)).aestronglyMeasurable
    (.of_forall hb)

end

end QED.ChainPilot.Mixed
end
