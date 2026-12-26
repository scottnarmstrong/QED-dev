/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.LocalValue
public import QED.FourLoop.SetOne.CubicFixedMove
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fixed-transfer Pauli numerators for all five local hosts
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Local
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Dirac QED.ChainProof.SetECtLine
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.TwoLoop.Insertion
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
variable {p' p : Vec} {n r : ℕ}
variable {s : ℕ}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit
open QED.TwoLoop.VPUnitNested QED.TwoLoop.VPHalfAtLimit QED.TwoLoop.VPHalfAtGen
open QED.TwoLoop.CountertermLimit QED.TwoLoop.LimitCovariance QED.TwoLoop.ReflCovariance
open QED.ChainProof.CtLoB QED.ChainProof.SetCPauli QED.ChainProof.SetCMainB
open QED.GradedProof.X0 (AffPoly)
open QED.OneLoop (energyFirstIntegral denom)
open QED.ChainPilot.KS (Physical)
variable {d : Fin 2} {T : ℝ}
open QED.ChainProof.HCBB2 QED.ChainProof.SetCRegDisp
open QED.TwoLoop.VPHalfAtAssembly
open QED.OneLoop.VertexLimit
open QED.Integration (feynmanMeasure)
open scoped Real
open QED.TwoLoop.VPHalf QED.ChainProof.HCSide
open QED.ChainPilot.Cubic (charge)

theorem current_value (hp : Regulated P) (ht : Photon.admits P T)
    (hs : Shell P p' p) (hb : band P p' p) (D : Ct) (i : Fin 3) :
    pauliNum P.m p' p (Unity.read (current i) P D T p' p) =
      base P * d₁ P D * GV P T p' p := by
  apply test_value hp ht hb (Drive.charge i)
  exact ((g_val hp ht hs).mul _).changeFn fun he k => (current_density hp hs D T i he k).symm

theorem kinetic_value (hp : Regulated P) (ht : Photon.admits P T)
    (hs : Shell P p' (restMomentum P.m)) (hb : band P p' (restMomentum P.m)) (D : Ct) (i : Fin 2) :
    let q := restMomentum P.m
    pauliNum P.m p' q (Unity.read (kinetic i) P D T p' q) =
      base P * (w P D * GV P T p' q + b P D * MV P T p' q i.rev) := by
  intro q
  apply test_value hp ht hb (Drive.mass_ct i)
  exact (reduced_val hp ht hs D i.rev).changeFn fun he k => (kinetic_density hp hs D T i he k).symm

theorem along (hp : Regulated P) :
    ∀ᶠ v in 𝓝[≠] (0 : ℝ), v ∈ Set.Ioo (-1:ℝ) 1 ∧
      Shell P (curveMomentum P.m v) (restMomentum P.m) ∧
      band P (curveMomentum P.m v) (restMomentum P.m) := by
  have he : Set.Ioo (-1:ℝ) 1 ∈ 𝓝[≠] (0:ℝ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) zero_lt_one)
  filter_upwards [he,self_mem_nhdsWithin,nhdsWithin_le_nhds (Unity.nearby hp)] with v hv h hn
  exact ⟨hv,⟨dot_curveMomentum _ hv,dot_restMomentum,curveMomentum_pos hp.hm hv,
    restMomentum_pos hp.hm,(dot_curveMomentum_sub _ hv).symm ▸ curveQ_pos _ hp.hm hv h⟩,hn.1⟩

theorem kernel (P : Params) (T s : ℝ) (z : ℝ × ℝ) :
    kernG P.m s 2 (poles P T) z = kernVP P.m P.mγ P.Λ (Drive.mass P T) s z := by
  simp only [kernG,poles,specMs,Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,kernVP,kern5]
  ring

def atG (P : Params) (T s : ℝ) :=
  P.e^2 / (8*π^2) * ∫ z, kernVP P.m P.mγ P.Λ (Drive.mass P T) s z ∂feynmanMeasure

def atM (P : Params) (T : ℝ) (d : Fin 2) (s : ℝ) :=
  combW P.m s (poles P T) d

def shape (m : ℝ) (s : ℝ) : ℂ := s * (4*(m:ℂ)^2 + s)^2
def gainG (P : Params) : ℂ := I * P.e / P.m
def gainM (P : Params) : ℂ := I * ((π^2/6:ℝ):ℂ) * (4*kappa P.e)

theorem valueG (P : Params) (T : ℝ) (p' p : Vec) :
    let s := Minkowski.dot (p'-p) (p'-p)
    GV P T p' p = gainG P * shape P.m s * (atG P T s:ℂ) := by
  intro s
  simp only [GV,valG,kernel,atG,pauliConst,gainG,shape,s]
  ring

theorem valueM (P : Params) (T : ℝ) (p' p : Vec) (d : Fin 2) :
    let s := Minkowski.dot (p'-p) (p'-p)
    MV P T p' p d = gainM P * shape P.m s * (atM P T d s:ℂ) := by
  intro s
  change I * ((π^2/6:ℝ):ℂ) * (4*kappa P.e * shape P.m s) * (atM P T d s:ℂ) = _
  simp only [gainM,mul_assoc]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Local
end
