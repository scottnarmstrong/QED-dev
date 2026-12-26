/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixTilt

/-!
# The same line estimates hold on the rectangle and on the tilted integration domain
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


theorem argument_est (he : 0 < P.ε) (hu : u ≤ 1) {z : Y → ℂ} (hz : ∀ j, z j ∈ rotRect u)
    (x : Y → ℝ) (v : Spatial) :
    Estimates P (asRadius x) (fun j => arg (z j) (x j) v) := by
  have h0 : u * (0:ℝ)^2 ≤ P.ε / 4 := by simp; positivity
  refine ⟨fun m j => nz_rect (hz j) he h0 v (x j) rfl m,
    ⟨3 + ‖v‖,by positivity,fun j i => arg_coord (hz j) hu _ _ i⟩,fun m => ?_⟩
  have hA := kRect_pos (a:=0) (add_nonneg (sq3_nonneg v) (sq_nonneg m)) he
  refine ⟨kRect 0 (sq3 v + m^2) P.ε * 2,by positivity,fun j => ?_⟩
  rw [norm_mul,norm_pow,Radius.norm]
  refine (mul_le_mul_of_nonneg_left (norm_inv_denC_rect (hz j) he h0 m v (x j) rfl)
    (sq_nonneg _)).trans ?_
  change height (x j)^2 * (_ / _) ≤ _
  unfold height
  rw [Real.norm_eq_abs,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (_^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  nlinarith [sq_abs (x j),sq_nonneg (1-|x j|)]

def rectangle (he : 0 < P.ε) (hu : u ≤ 1) {z : Y → ℂ} (hz : ∀ j, z j ∈ rotRect u) :
    Track P Y ℝ where
  rel x X := ∃ v, ∀ j, X j = arg (z j) (x j) v
  plus := by
    rintro x y X Z ⟨w,hw⟩ ⟨v,hv⟩
    exact ⟨w+v,fun j => by dsimp only;rw [hw,hv,arg_add]⟩
  neg := by
    rintro x X ⟨w,hw⟩
    exact ⟨-w,fun j => by dsimp only;rw [hw,arg_neg]⟩
  est := by
    rintro x X ⟨w,hw⟩
    rw [funext hw]
    exact argument_est he hu hz x w

theorem tilt_est (he : 0 < P.ε) (hs : 0 < s) (ht : s ≤ 1) (x : Y → Vec) :
    Estimates P (asRadius x) (fun j => tilt (1+s*I) (x j)) := by
  have hz := one_add_mem_rotRect hs.le (le_refl s)
  refine ⟨fun m j => tilt_nonzero hz he _ m,
    ⟨4,by norm_num,fun j i => tilt_coord hz ht _ i⟩,fun m => ?_⟩
  have := kRot_pos (a:=0) hs he
  refine ⟨3 * kRot s 0 P.ε,by positivity,fun j => ?_⟩
  rw [norm_mul,norm_pow,Radius.norm]
  have h := (norm_inv_denC_rot' hs he m (Fin.tail (x j)) (x j 0)).trans
    (mul_le_mul_of_nonneg_left (inv_sig (x j) 2) (by positivity))
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (height (x j)))).trans_eq ?_
  have := height_pos (x j)
  field_simp

def tilted (Y : Type) (he : 0 < P.ε) (hs : 0 < s) (ht : s ≤ 1) :
    Track P Y Vec where
  rel x X := ∀ j, X j = tilt (1+s*I) (x j)
  plus := fun hx hy j => by dsimp only;rw [hx,hy,tilt_add]
  neg := fun hx j => by dsimp only;rw [hx,tilt_neg]
  est := fun hx => by rw [funext hx]; exact tilt_est he hs ht _

end

end QED.ChainPilot.Mixed
end
