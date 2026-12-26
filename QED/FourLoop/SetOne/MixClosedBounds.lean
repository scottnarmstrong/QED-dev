/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixDoubleReal

/-!
# Uniform estimates including internal photons and the fermion mass insertion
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


variable {Y E : Type} {n : ℕ}


variable {R : Radius Y}

theorem Estimates.photon {S : Radius Y} {q : Y → Mom} (h : Estimates P S q)
    (a b : Id) : Uniform (fun y => S.val y^4 * phC P.mγ P.Λ P.ε (q y) a b) := by
  refine ((Uniform.const ((Minkowski.metric a b:ℂ) * ((P.Λ:ℂ)^2-(P.mγ:ℂ)^2))).mul
    ((h.inv P.mγ).mul (h.inv P.Λ))).congr (fun y => ?_)
  have h1 := h.nz P.mγ y
  have h2 := h.nz P.Λ y
  unfold phC
  field_simp
  unfold denC
  ring

theorem two_bound {S T : Radius Y} {x y : Y → Mom} (hp : Energy.Regular P)
    (hx : Estimates P S x) (hy : Estimates P T y)
    (hr : ∀ j, R.u j ≤ S.u j) (ht : ∀ j, R.u j ≤ T.u j) (a : Duo) (c : Extra) :
    Uniform (fun j => R.val j^4 * (S.val j * T.val j) * twoC P a c (x j) (y j)) := by
  have he : EvenJet R (fun _ => 1) (fun m j => extraC P m (y j) c) := by
    rcases c with _|⟨b,d⟩
    · simp only [extraC]
      exact ⟨Jet.const ((1:ℂ) • (1:Mat)),fun _ _ => by rw [Matrix.mul_one,gamma5_mul_gamma5]⟩
    · exact hy.insertion ht b d
  have ht' := (((hx.pair hr a.1).times (hy.pair ht a.2)).times he).trace hp
  simp only [mul_one] at ht'
  refine ht'.congr (fun j => ?_)
  rw [mul_assoc (R.val j ^ 4)]
  rfl

def scale4 {Y : Type} (S : Id → Radius Y) (j : Y) :=
  (S 0).val j * (S 1).val j * (S 2).val j * (S 3).val j

theorem four_bound {S : Id → Radius Y} {T : Radius Y}
    {x : Y → Id → Mom} {y : Y → Mom} (hp : Energy.Regular P)
    (hx : ∀ i, Estimates P (S i) (fun j => x j i)) (hy : Estimates P T y)
    (hr : ∀ i j, R.u j ≤ (S i).u j) (a : Id → Id → Id → Id) :
    Uniform (fun j => R.val j^4 * scale4 S j * T.val j^4 * fourC P a (x j) (y j)) := by
  simp only [fourC,Finset.mul_sum]
  refine Uniform.sum _ fun u => Uniform.sum _ fun v => ?_
  have h := (((((hx 0).pair (hr 0) (a u v 0)).times ((hx 1).pair (hr 1) (a u v 1))).times
    ((hx 2).pair (hr 2) (a u v 2))).times ((hx 3).pair (hr 3) (a u v 3))).trace hp
  refine ((hy.photon u v).mul h).congr (fun j => ?_)
  unfold scale4 pairC
  ring

end

end QED.ChainPilot.Mixed
end
