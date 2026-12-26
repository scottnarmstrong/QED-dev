/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Roster.DonorProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The line and charge coefficients at the raised grade
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof QED.ChainProof.SetCLink QED.ChainProof.SetCPauli
open QED.TwoLoop.Relabel QED.TwoLoop.Enumeration
open QED.OpenCatalogue QED.OpenCatalogue.Routing
open scoped QED.TwoLoop.Enumeration
namespace QED.OrderNine.Campaign.Donor
noncomputable section
variable {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
variable {P : Params} {D E : Ct} {p' p : Momentum} {μ i j : Fin 4}
open QED.TwoLoop.PauliZero QED.TwoLoop.PauliZeroLimit QED.TwoLoop.PauliZeroExplicit
open QED.TwoLoop.LimitCovariance QED.OneLoop QED.ChainProof.SetEFixed
open QED.ChainProof.SetCRegDisp
variable {q : ℝ}

def a (P : Params) := dVk P.m P.mγ P.Λ
def b (P : Params) := dVm P.m P.mγ P.Λ
def c (P : Params) := sPauliB0 P P.mγ P.Λ / 2

def linearForm (P : Params) (x y z : ℝ) :=
  2*(a P * y + b P * z) + 3*(c P * x)

def unit (P : Params) := I * ((P.e^2/(4*Real.pi^2):ℝ):ℂ)

theorem line (hp : QED.ChainPilot.KS.Physical P) (D : Ct) (k : Fin 5) (hk : k.val < 2) :
    ctZero (sCls k) (scaled P D) / (64 * (P.e:ℂ) * (P.m:ℂ)^5) =
      unit P * ((a P * (scaled P D).δ₂ + b P * (scaled P D).δm : ℝ):ℂ) := by
  have hv : ctZero (sCls k) (scaled P D) =
      16 * I * (P.e:ℂ)^3 * (P.m:ℂ)^5 *
      (((scaled P D).δ₂ * a P + (scaled P D).δm * b P : ℝ):ℂ) / (Real.pi:ℂ)^2 := by
    fin_cases k
    · exact d2OutZero_eq _ hp.hm hp.hγ hp.hL
    · exact d2InZero_eq _ hp.hm hp.hγ hp.hL
    all_goals simp at hk
  have he := ofReal_ne_zero.mpr hp.he
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hv,unit]
  push_cast
  field_simp
  ring

theorem vertex (hp : Regulated P) (D : Ct) (k : Fin 5) (hk : 2 ≤ k.val) :
    ctZero (sCls k) (scaled P D) / (64 * (P.e:ℂ) * (P.m:ℂ)^5) =
      unit P * ((c P * (scaled P D).δ₁ : ℝ):ℂ) := by
  have hv : ctZero (sCls k) (scaled P D) = d1Zero (scaled P D) := by
    fin_cases k
    all_goals first | rfl | simp at hk
  have he := ofReal_ne_zero.mpr hp.he
  have hm := ofReal_ne_zero.mpr hp.hm.ne'
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hv,d1Zero,unit,c,show oneLoopPauliZero (scaled P D) = sPauliB0 P P.mγ P.Λ from rfl,
    show (scaled P D).m = P.m from rfl,show (scaled P D).e = P.e from rfl]
  push_cast
  field_simp
  ring
end
end QED.OrderNine.Campaign.Donor
end
