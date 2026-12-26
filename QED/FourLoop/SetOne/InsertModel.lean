/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.InsertCut
public import QED.GradedProof.RPi4FaceIdDone
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite fermion-mass formula for QED-dev's polarization after the photon limit
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.Corner
open QED.Chain QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp QED.ChainProof.SetAKS
namespace QED.ChainPilot.Insert
noncomputable section

open QED.WickModel (Params)
open QED.Graded QED.GradedProof.RPi4

def empty : Fin 0 → ℝ := Fin.elim0

def limitModel (P : Params) (M N c d q : ℝ) :=
  asmPolLim (asmΦ P empty M N c d empty empty empty empty)
    leptonRep P.e (P.m^2*q) / (P.e:ℂ)^4

theorem block_data {P : Params} (he : P.e ≠ 0) (hm : 0 < P.m) :
    DecRep P empty (decT ksG ksPhi ksKappa) := by
  obtain ⟨a,b,h⟩ := ksV_setAKSFix_of_core ksWY_ksCore he
  exact decRep_ksG_of_scal P empty he hm (fun i => i.elim0)
    (faceId_decFaceGen_all _) h

theorem dec_piece {m M : ℝ} (_hm : 0 < m) (q : ℝ) :
    decT ksG ksPhi ksKappa m (M^2) (m^2*q) =
      ((amplitude (M^2/m^2) q/(16*π^4):ℝ):ℂ) := by
  rw [decT,ksG,ksPhi,ksKappa,amplitude,show m^2*q/(M^2) = q/(M^2/m^2) by
    rw [div_div_eq_mul_div,mul_comm]]
  push_cast
  ring

variable {P : Params} {M N c d : ℝ}

theorem model (he : P.e ≠ 0) (hm : 0 < P.m)
    (hM : P.m < M) (hN : P.m < N) (hc : 1+c+d=0)
    (hd : P.m^2 + c*M^2 + d*N^2=0) {q : ℝ} (hq : 0 ≤ q) :
    limitModel P M N c d q =
    (((amplitude 1 q + (c*amplitude (M^2/P.m^2) q + d*amplitude (N^2/P.m^2) q))/
        (16*π^4):ℝ):ℂ) := by
  have hq' : -(4*P.m^2) < P.m^2*q := by nlinarith [mul_nonneg (sq_nonneg P.m) hq]
  have h := block_data he hm M N c d hM hN hc hd empty empty empty empty
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) _ hq'
  rw [limitModel,h,Finset.sum_of_isEmpty,add_zero,decBlock,dec_piece hm,dec_piece hm,dec_piece hm,
    div_self (pow_ne_zero 2 hm.ne')]
  push_cast
  ring

def spacelike (P : Params) (M N c d x : ℝ) :=
  setCLambda x * (16*π^4 * (limitModel P M N c d (setCKQ x)).re)

theorem spacelike_has (he : P.e ≠ 0) (hm : 0 < P.m)
    (hM : P.m < M) (hN : P.m < N) (hc : 1+c+d=0)
    (hd : P.m^2 + c*M^2 + d*N^2=0) :
    Has μ (spacelike P M N c d) (heavy (M^2/P.m^2) (N^2/P.m^2) c d) := by
  have hs (t : ℝ) (ht : P.m < t) : 1 ≤ t^2/P.m^2 :=
    (one_le_div (pow_pos hm _)).mpr (pow_le_pow_left₀ hm.le ht.le 2)
  have h {s : ℝ} (hs : 1 ≤ s) := line_has vertex_size spectral_size hs
  refine ((h le_rfl).add (((h (hs M hM)).mul c).add
    ((h (hs N hN)).mul d))).of_ae ?_ rfl
  filter_upwards [inside] with x hx
  rw [spacelike,model he hm hM hN hc hd (Same.qnn hx),Complex.ofReal_re,
    mul_div_cancel₀ _ (show (16:ℝ)*π^4 ≠ 0 by positivity)]
  unfold lineAt
  ring

end
end QED.ChainPilot.Insert
end
