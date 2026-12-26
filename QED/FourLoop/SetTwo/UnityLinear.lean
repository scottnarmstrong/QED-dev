/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.UnityDisp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An energy-first sum and its limit from the total and one known summand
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

open QED.TwoLoop.ClassLimit QED.TwoLoop.ClassIntegrable

theorem split_limit {f : Filter ℝ} [f.NeBot] {H G K : ℝ → ℂ} {h g : ℂ} (a b : ℂ)
    (hh : Tendsto H f (𝓝 h)) (hg : Tendsto G f (𝓝 g))
    (he : ∀ᶠ u in f, H u = a * G u + b * K u) :
    h = a * g + b * limUnder f K := by
  by_cases hb : b = 0
  · simp only [hb,zero_mul,add_zero] at he ⊢
    exact tendsto_nhds_unique hh ((hg.const_mul a).congr' (he.mono fun _ h => h.symm))
  have hk : Tendsto K f (𝓝 ((h-a*g)/b)) := by
    refine ((hh.sub (hg.const_mul a)).div_const b).congr' ?_
    filter_upwards [he] with u hu
    rw [hu,add_sub_cancel_left,mul_div_cancel_left₀ _ hb]
  rw [hk.limUnder_eq,mul_div_cancel₀ _ hb,add_sub_cancel]

theorem change (i : Fin 12) (F : E 2 → ℂ) :
    jointEnergyFirstIntegral 2 (fun x => F (move i x)) = jointEnergyFirstIntegral 2 F := by
  exact jointEnergyFirstIntegral_eq_of_comp (Unity.shift (repBClass i)) (det _) 0
    (fun x => by rw [add_zero]; rfl)

theorem changeInt (i : Fin 12) {F : E 2 → ℂ} (h : jointEnergyFirstIntegrable 2 F) :
    jointEnergyFirstIntegrable 2 (fun x => F (move i x)) := by
  exact jointEnergyFirstIntegrable_of_comp (Unity.shift (repBClass i)) (det _) 0 h
    (fun x => by rw [add_zero]; rfl)

theorem integrate (i : Fin 12) {H G K : E 2 → ℂ} (a b : ℂ)
    (hh : jointEnergyFirstIntegrable 2 H) (hg : jointEnergyFirstIntegrable 2 G)
    (he : ∀ x, H x = a * G (move i x) + b * K (move i x)) :
    jointEnergyFirstIntegral 2 H =
      a * jointEnergyFirstIntegral 2 G + b * jointEnergyFirstIntegral 2 K := by
  have h₁ := jointEnergyFirstIntegrable_const_mul a (changeInt i hg)
  have h₂ : jointEnergyFirstIntegrable 2 (fun x => b * K (move i x)) := by
    have eq : (fun x => b * K (move i x)) = fun x => H x + -1 * (a * G (move i x)) := by
      funext x
      rw [he]
      ring
    rw [eq]
    exact jointEnergyFirstIntegrable_add hh (jointEnergyFirstIntegrable_const_mul _ h₁)
  rw [funext he,jointEnergyFirstIntegral_add h₁ h₂,jointEnergyFirstIntegral_const_mul,
    jointEnergyFirstIntegral_const_mul,change,change]
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Unity
end
