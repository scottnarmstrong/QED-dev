/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityBare
public import QED.FourLoop.SetOne.CubicResolved
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common Pauli neighborhood for the on-shell and translated-contour formulas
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

abbrev VFn := QED.ChainProof.SetCMainB.Piece

def read (C : Plate n r s) (P : Params) (D : Ct) (T : ℝ) : VFn :=
  fun p' p μ => Matrix.of fun a b => C.value P D p' p (a,b,μ) T

theorem at_curve (m : ℝ) : Drive.Near (curveMomentum m) := by
  let f : ℂ → CVec := fun z =>
    ![(m:ℂ)*(1+z^2)/(1-z^2), 2*(m:ℂ)*z/(1-z^2),0,0]
  refine ⟨f,?_,?_⟩
  · have hh : ∀ᶠ z in 𝓝 (0:ℂ), 1-z^2 ≠ 0 :=
      (continuousAt_const.sub (continuousAt_id.pow 2)).eventually_ne (by simp)
    filter_upwards [hh] with z hz
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j <;> simp [f] <;> fun_prop (disch:=assumption)
  · intro u
    funext j
    fin_cases j <;> simp [f,curveMomentum,cv]

theorem at_rest (m : ℝ) : Drive.Near (fun _ => restMomentum m) :=
  ⟨fun _ => cv (restMomentum m),Eventually.of_forall fun _ => differentiableAt_const _,fun _ => rfl⟩

theorem rest_band (hp : Regulated P) :
    band P (restMomentum P.m) (restMomentum P.m) := by
  have hd := (Coil.width hp).1
  simp [band,restMomentum,hd]

theorem nearby (hp : Regulated P) :
    ∀ᶠ u in 𝓝 (0:ℝ), band P (curveMomentum P.m u) (restMomentum P.m) ∧
      Shell P (restMomentum P.m) (curveMomentum P.m u) := by
  have h : ContinuousAt (fun u => curveMomentum P.m u 0) 0 := by
    simp only [curveMomentum,Matrix.cons_val_zero]
    fun_prop (disch:=norm_num)
  have he : ∀ᶠ u in 𝓝 (0:ℝ), |curveMomentum P.m u 0 - P.m| < delta P/2 :=
    (h.sub continuousAt_const).abs.eventually_lt continuousAt_const (by
      simp only [Pi.sub_apply,curveMomentum_zero]
      exact (rest_band hp).2)
  filter_upwards [he,Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with u hu hv
  exact ⟨⟨(rest_band hp).1,hu⟩,⟨dot_restMomentum,dot_curveMomentum _ hv,
    (dot_curveMomentum_sub _ hv).symm ▸ curveQ_nonneg _ hv⟩⟩

theorem congr_near {F G : VFn} {Z : ℂ} (h : PiecePauli m F Z)
    (he : ∀ᶠ u in 𝓝 (0:ℝ), F (curveMomentum m u) (restMomentum m) =
      G (curveMomentum m u) (restMomentum m)) : PiecePauli m G Z := by
  have hn : Tendsto (fun u : ℝ => -u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  refine Tendsto.congr' ?_ h
  filter_upwards [nhdsWithin_le_nhds he,nhdsWithin_le_nhds (hn.eventually he)] with u ha hb
  simp only [evenQuot,ha,hb]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
