/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityPath
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pauli limits of the two independent components at every required sample
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.ChainProof.SetCLink QED.ChainProof.SetCUnitM QED.ChainProof.SetCMain
open QED.ChainProof.SetCMainB QED.ChainProof.SetCUnit
open QED.TwoLoop.Enumeration QED.TwoLoop.LimitCovariance
open QED.Integration.TwoLoop (lineDenom lineMomentum castLoopMatrix class5LoopMatrix pvLines)
open QED.ChainPilot.Mixed (realize)
variable {i : Fin 12} {T : ℝ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.ChainProof.SetCRegDisp
open QED.ChainPilot.KS (Physical)

theorem pauliG (hp : Regulated P) (ht : Photon.admits P T) (i : Fin 12) :
    PiecePauli P.m (fun p' p => G i P p p' T)
      (4 * kerT (repBClass i) P (repBSlot i) P.mγ P.Λ T) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := floor_ok hp ht
  have h := tendsto_unitMPauliS_div_pow (repBClass_mem i) P hp.hm (four_le_repBSlot i)
    h₀ (massesGe_repB h₁ h₂) 2 (by decide : 2 ≤ 3) (trailOne_repBKappa (1/2))
    (extraGe_repB half_mem h₃ h₁ h₂)
  have he : VPHalfAtAssembly.specMu (half P T) (1/2) = Real.sqrt (P.m^2*T) := by
    rw [VPHalfAtAssembly.specMu,half,div_pow,Drive.mass_sq hp ht]
    congr 1
    ring
  rw [unitMPauliZeroPow_repB_eq (repBClass_mem i) P hp.hm (four_le_repBSlot i)
    h₀ h₁ h₂ half_mem h₃,he,
    show (((1/2 * (1-1/2):ℝ):ℂ))⁻¹ = 4 by norm_num] at h
  exact tendsto_evenQuot_of_div h

theorem pauliK (hp : Physical P) (ht : Photon.admits P T) (i : Fin 12) :
    PiecePauli P.m (fun p' p => K i P p p' T)
      (kkLimP P i (half P T) (1/2)) := by
  have hk : 0 < half P T := half_pos (Drive.mass_pos hp.toRegulated ht)
  have h := QED.ChainPilot.Cubic.Long.kkPauliW_kkHPos (i:=i) hp.hm hp.hγ hp.hL.le hk
  have hh : Tendsto (evenQuot (kkPT P i (half P T) (1/2))) (𝓝[≠] 0)
      (𝓝 (kkLimP P i (half P T) (1/2))) :=
    tendsto_nhds_limUnder (h.1 _ half_mem)
  have he (u : ℝ) :
      pauliNum P.m (curveMomentum P.m u) (restMomentum P.m)
        (K i P (restMomentum P.m) (curveMomentum P.m u) T) = kkPT P i (half P T) (1/2) u := by
    rw [pauliNum_eq_sum,kkPT,kkPW,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,K,Matrix.of_apply]
  unfold PiecePauli
  simp_rw [he]
  exact hh

def divisor (P : Params) := 64*(P.e:ℂ)*(P.m:ℂ)^5

theorem divisor_ne (hp : Regulated P) : divisor P ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hp.he))
    (pow_ne_zero 5 (ofReal_ne_zero.mpr hp.hm.ne'))

theorem combined (hp : Regulated P) (i : Fin 12) (T : ℝ) :
    cG P * (4 * kerT (repBClass i) P (repBSlot i) P.mγ P.Λ T) +
      cK P * kkLimP P i (half P T) (1/2) =
    divisor P * uBD P i P.mγ P.Λ T := by
  let g := kerT (repBClass i) P (repBSlot i) P.mγ P.Λ T
  let k := kkLimP P i (half P T) (1/2)
  change cG P * (4*g) + cK P * k =
    divisor P * (-(vpCst P * wD P 1 / divisor P) * g +
      -(vpCst P * wKD P 1 / divisor P) * (1/4*k))
  have hd := divisor_ne hp
  unfold cG cK
  field_simp
theorem barePauli (hp : Physical P) (ht : Photon.admits P T) (i : Fin 12) (D : Ct) :
    PiecePauli P.m (read (bare i) P D T) (divisor P * uBD P i P.mγ P.Λ T) := by
  rw [← combined hp.toRegulated]
  refine congr_near (((pauliG hp.toRegulated ht i).smul (cG P)).add
    ((pauliK hp ht i).smul (cK P))) ?_
  filter_upwards [nearby hp.toRegulated] with u hu
  funext μ
  ext a b
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact (identified hp.toRegulated hu.2 hu.1 ht i D (a,b,μ)).symm

end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
