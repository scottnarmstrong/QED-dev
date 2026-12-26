/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.MixTrack

/-!
# Simultaneous rotation of all loop energies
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


def tilt (z : ℂ) (k : Vec) := arg z (k 0) (Fin.tail k)

theorem tilt_cons (z : ℂ) (t : ℝ) (v : Spatial) :
    tilt z (Fin.cons t v) = arg z t v := by
  simp [tilt]

theorem tilt_one (k : Vec) : tilt 1 k = cv k := by
  rw [← Fin.cons_self_tail k,tilt_cons,cv_cons]
  simp [Energy.arg]

theorem arg_add (z : ℂ) (x y : ℝ) (w v : Spatial) :
    arg z (x+y) (w+v) = arg z x w + arg z y v := by
  simp [Energy.arg,mk_add,mul_add]

theorem arg_neg (z : ℂ) (x : ℝ) (w : Spatial) :
    arg z (-x) (-w) = -arg z x w := by simp [Energy.arg,mk_neg]

theorem tilt_add (z : ℂ) (k q : Vec) :
    tilt z (k+q) = tilt z k + tilt z q :=
  arg_add z _ _ _ _

theorem tilt_neg (z : ℂ) (k : Vec) : tilt z (-k) = -tilt z k :=
  arg_neg z _ _

theorem tilt_sub (z : ℂ) (k q : Vec) :
    tilt z (k-q) = tilt z k - tilt z q := by
  simp only [sub_eq_add_neg,tilt_add,tilt_neg]

theorem tilt_zero (z : ℂ) : tilt z 0 = 0 := by
  simpa using tilt_sub z 0 0

@[fun_prop] theorem tilt_cont (z : ℂ) : Continuous (tilt z) := by
  have h : Continuous (fun k : Vec => (k 0,Fin.tail k)) :=
    (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)
  exact continuous_pi fun i => (Energy.arg_cont z i).comp h

theorem tilt_nonzero {u : ℝ} {z : ℂ} (hz : z ∈ rotRect u)
    (he : 0 < P.ε) (k : Vec) : NZ P.ε (tilt z k) :=
  nz_rect hz he (show u * (0:ℝ)^2 ≤ P.ε/4 by simp; positivity) (Fin.tail k) (k 0) rfl

theorem inv_sig (x : Vec) (n : ℕ) :
    (sig (x 0) (Fin.tail x))⁻¹ ^ n ≤ (height x ^ n)⁻¹ := by
  have h := inv_sig_pow_le (x 0) (Fin.tail x) n
  rwa [Fin.cons_self_tail,jb] at h

theorem tilt_coord {u : ℝ} {z : ℂ} (hz : z ∈ rotRect u) (hu : u ≤ 1)
    (k : Vec) (i : Id) : ‖tilt z k i‖ ≤ 4 * height k := by
  refine (norm_mk_le _ _ _).trans ?_
  rw [ofReal_zero,add_zero,norm_mul,norm_real]
  have h0 : ‖k 0‖ ≤ ‖k‖ := norm_le_pi_norm _ _
  have ht : ‖Fin.tail k‖ ≤ ‖k‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => norm_le_pi_norm k j.succ
  unfold height
  nlinarith [mul_le_mul (norm_le_of_mem_rotRect hz hu) h0 (norm_nonneg (k 0)) (by norm_num : (0:ℝ) ≤ 3)]

theorem arg_coord {u : ℝ} {z : ℂ} (hz : z ∈ rotRect u) (hu : u ≤ 1)
    (t : ℝ) (v : Spatial) (i : Id) : ‖arg z t v i‖ ≤ (3+‖v‖)*height t := by
  unfold height Energy.arg
  refine (norm_mk_le _ _ _).trans ?_
  rw [ofReal_zero,add_zero,norm_mul,norm_real]
  nlinarith [mul_le_mul_of_nonneg_right (norm_le_of_mem_rotRect hz hu) (norm_nonneg t),
    mul_nonneg (norm_nonneg v) (norm_nonneg t)]

end

end QED.ChainPilot.Mixed
end
