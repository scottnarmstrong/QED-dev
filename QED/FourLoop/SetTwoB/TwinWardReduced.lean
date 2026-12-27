/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinWardIntegral
public import QED.FourLoop.SetTwo.SolitarySymmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The six-diagram II(b) value with no double longitudinal integral
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward
noncomputable section
variable {P : Params} {D : Ct} {m ε : ℝ}
open QED.Dirac
open QED.ChainPilot.Mixed (Ends basis Linear)
open QED.ChainProof.SetALinkV
open QED.PowerCounting.Detour
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.Marked.Coil.Panel.Ports
variable {p' p : Vec} {k l : CVec} {T U : ℝ}

open QED.ChainProof.CtLoB
open QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZero
open QED.PowerCounting.Polarization (companion companion_prod num_prod slash_add_complex)

open QED.ChainPilot.Marked.Coil
open QED.ChainPilot.Mixed (realize)
open QED.Integration.ThreeLoop
open QED.TwoLoop.JointIntegralInvariance

open Photon.Distinct
open QED.ChainProof.SetECtLine (lineProd)
variable {u : ℝ}

open QED.OrderNine.Campaign

def atTransfer (P : Params) (T U : ℝ) (u : ℝ) :=
  ∫ x, fewer P T U (curveMomentum P.m u) (restMomentum P.m) x

theorem along (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (D : Ct) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ),
      Integrable (fewer P T U (curveMomentum P.m u) (restMomentum P.m)) ∧
      atTransfer P T U u = Photon.Distinct.numerator P D u (T,U) +
        Photon.Distinct.numerator P D u (U,T) := by
  filter_upwards [nhdsWithin_le_nhds (Unity.nearby hp),along_zero hp ht hu] with u hb hd
  exact integral hp ht hu hb.1 hd D

theorem goes (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (D : Ct) :
    Tendsto (evenQuot (atTransfer P T U)) (𝓝[≠] 0)
      (𝓝 (Photon.Distinct.image P D (T,U) + Photon.Distinct.image P D (U,T))) := by
  have ha := large hp ht
  have hb := large hp hu
  have hl := Photon.Distinct.converge hp D (show allowed P (T,U) from ⟨ha,hb⟩)
  have hr := Photon.Distinct.converge hp D (show allowed P (U,T) from ⟨hb,ha⟩)
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)).neg
    · filter_upwards [self_mem_nhdsWithin] with t hh
      exact neg_ne_zero.mpr (show t ≠ (0:ℝ) from hh)
  refine (hl.add hr).congr' ?_
  have he := along hp ht hu D
  filter_upwards [he,hn.eventually he] with u he hn'
  dsimp only [Photon.Distinct.quotient,evenQuot]
  rw [he.2,hn'.2]
  ring

def realAt (P : Params) (T U : ℝ) (u : ℝ) :=
  (Soft.reading P (evenQuot (atTransfer P T U) u) +
    Solitary.localPart P T U + Solitary.localPart P U T) / 2

theorem reduced (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) :
    Tendsto (realAt P T U) (𝓝[≠] 0) (𝓝 (Solitary.symmetric P T U)) := by
  have h : Continuous (Soft.reading P) := by unfold Soft.reading; fun_prop
  have h₁ := h.continuousAt.tendsto.comp (goes hp ht hu Source.Reduction.off)
  have he (z w : ℂ) : Soft.reading P (z+w) = Soft.reading P z + Soft.reading P w := by
    rw [Soft.reading,Soft.reading,Soft.reading,add_div,add_re,mul_add]
  rw [he] at h₁
  convert ((h₁.add_const (Solitary.localPart P T U)).add_const
    (Solitary.localPart P U T)).div_const 2 using 2
  · rfl
  unfold Solitary.symmetric Solitary.pairValue
  congr 1
  ring
end
end QED.ChainPilot.Twin.Ward
end
