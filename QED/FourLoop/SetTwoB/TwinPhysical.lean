/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinOrdered
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An end-to-end criterion for the physical II(b) block and a rigorous interval
-/

@[expose] public section
open Real MeasureTheory Filter Topology Set
open QED.WickModel (Params)
namespace QED.ChainPilot.Twin
noncomputable section
open QED.ChainPilot.Same (PV)
open QED.ChainPilot.Same.Folded
open QED.ChainPilot.Same.Spectral (fourth fourth_pos fourth_nn fourth_sq)
open QFT.Corner (J μ square inside both one_has)
variable {a b c d u v L : ℝ}
variable {B : ℝ} {K : Kernel} {f g : ℝ → ℝ}
open QED.ChainPilot.Insert (Cut photon)
open QED.OrderNine QED.ChainProof.SetCRegDisp
variable {P X : Params}
open QED.ChainPilot.Marked.Coil.Panel
open QED.ChainPilot.KS (Physical)
open QFT.Fold.Extension (simple)

def Pass (K : Kernel) :=
  ∀ P : Params, P.e ≠ 0 → 0 < P.m → Control (stage P) K

theorem cutoff (hK : Bound K B) (hc : Control (stage P) K) (he : P.e ≠ 0) (hm : 0 < P.m)
    {η : ℝ} (hη : 0 < η) :
    Cutoffs P fun X => |Solitary.full X - target K| < η := by
  obtain ⟨L,hL,hb⟩ := heavy_tolerance hK (half_pos hη)
  have high (x : ℝ) (hx : L^2*P.m < x) : L^4 ≤ x^2/P.m^2 := by
    rw [←div_pow,show (4:ℕ)=2*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) ((lt_div_iff₀ hm).mpr hx).le _
  refine ⟨L^2*P.m,fun m n c d ha hn ha' hn' hq hs => ?_⟩
  let H : Heavy P m n c d := ⟨he,hm,ha,hn,hq,hs⟩
  have ht := hb H.data (high _ ha') (high _ hn')
  obtain ⟨δ,hδ,U,hU⟩ := exists_of_eventually_regRange
    ((H.light hc).eventually (Metric.ball_mem_nhds _ (half_pos hη)))
  refine ⟨δ,hδ,U,fun p q hp _ hp' hq' => ?_⟩
  have hh := hU _ _ hp hp' hq'
  rw [Real.dist_eq] at hh
  exact (abs_sub_le _ (against (mixed H.data) K) _).trans_lt
    ((add_lt_add hh ht).trans_eq (add_halves η))

theorem physical (hK : Bound K B) (hc : Pass K)
    {s : OrderNine.Campaign.Scheme} (hs : Solitary.Sends s) :
    Block (Solitary.contribution s) (target K) := by
  apply (Solitary.exact hs).mpr
  intro P he hm η hη
  rw [add_zero]
  exact cutoff hK (hc P he hm) he hm hη

theorem numerical (hK : Bound K B) (hc : Pass K)
    {s : OrderNine.Campaign.Scheme} (hs : Solitary.Sends s)
    {A r : ℝ} (hr : |target K - A| ≤ r) :
    Band (Solitary.contribution s) A r := by
  apply (Solitary.approximate hs).mpr
  intro P he hm η hη
  have h := cutoff hK (hc P he hm) he hm hη
  exact Cutoffs.zip h h fun X _ _ hx _ => (abs_sub_le _ (target K) A).trans_lt
    (add_lt_add_of_lt_of_le hx hr)
end
end QED.ChainPilot.Twin
end
