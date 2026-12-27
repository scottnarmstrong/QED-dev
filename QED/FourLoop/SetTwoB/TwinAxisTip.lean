/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinAxisSandwich
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Both end terms of a single contraction disappear on the paired contour
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Twin.Ward.Axial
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

open Tube (turn strip)
variable {r b B : ℝ} {F : CVec → ℂ} {z : ℂ}

open QFT.Fold.Extension (height)
variable {x : Vec}

variable {f g : Vec → ℂ} {n a : ℤ} {i j : Id}

theorem tip_zero (hp : Regulated P) (ht : 4 ≤ T) (hu : 4 ≤ U) (hb : band P p' p)
    (h : External P.m p' p) :
    Average (fun x => pauliNum P.m p' p (scaled P T U (tip P.m p' p) x)) 0 := by
  obtain ⟨M,hM,hM'⟩ := end_shape hp h.outgoing hb.2 (metric_weight hp hu) (by decide)
  obtain ⟨N,hN,hN'⟩ := end_shape hp h.outgoing hb.2 (weight hp ht) (by decide)
  obtain ⟨X,hX,hX'⟩ := end_shape hp h.incoming hb.1 (weight hp ht) (by decide)
  obtain ⟨Y,hY,hY'⟩ := end_shape hp h.incoming hb.1 (metric_weight hp hu) (by decide)
  have he := h.ends hM'.wrap hN' hX' hY'.wrap
  rw [← he]
  refine Gives.project (F:=scaled P T U (tip P.m p' p)) ?_ _ _ _
  intro μ
  have ha := (hM.wrap.prod' hN).right (gamma μ)
  have hc := (hX.left (gamma μ)).prod hY.wrap
  refine (ha.add hc).eq fun x => ?_
  dsimp only [scaled,tip]
  simp only [wrap_scale,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add]
  rw [mul_comm (metric P U _)]
  rfl

theorem external_near (hp : Regulated P) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), band P (curveMomentum P.m u) (restMomentum P.m) ∧
    External P.m (curveMomentum P.m u) (restMomentum P.m) := by
  filter_upwards [nhdsWithin_le_nhds (Unity.nearby hp),
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one),
    self_mem_nhdsWithin] with u hb hu hn
  obtain ⟨ha,hb',hc,hd,hq⟩ :=
    QED.ChainProof.SetCRegDisp.isPairQ_curve' hp.hm hu (show u ≠ 0 from hn)
  refine ⟨hb.1,hp.hm,⟨?_,rfl,rfl⟩,⟨?_,rfl,rfl⟩,ha,hb',hq⟩
  · exact hc.ne'
  · exact hd.ne'
end
end QED.ChainPilot.Twin.Ward.Axial
end
