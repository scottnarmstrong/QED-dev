/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeRect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Link the analytic bubble to the original real energy-first prescription
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QED.Integration.ThreeLoop QED.OneLoop
variable {b : ℝ}

theorem rotate (hp : Regulated P) (he : 0 < ε) (y : Space) (a : Duo)
    (hb : |b| < P.m/2) :
    energyFirstIntegral (fun q => vacuumPolarizationIntegrand P ε (pack b y) q a.1 a.2) =
      totalAt P ε y a b := by
  let g : Times 1 → ℝ := fun τ => ((1+|τ 0|)^5)⁻¹
  let G : CLoops 1 → ℂ := fun w => vpC {P with ε} (mk b y) (w 0) a.1 a.2
  have hi := integrable hp he.le y a (on_real hb)
  have hv := volume_preserving_funUnique (Fin 1) Vec
  have hk : Integrable (fun x => G (bent 0 x)) :=
    (hv.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hh := integrable_inv_one_add_abs_pow (by decide : 2 ≤ 5)
  have hg : Integrable g := ((volume_preserving_funUnique (Fin 1) ℝ).integrable_comp
    hh.aestronglyMeasurable).mpr hh
  have hd (v : Spaces 1) (τ : Times 1) (z : ℂ) (hz : z ∈ rotRect 1) :
      DifferentiableAt ℂ G (move 0 z τ v) := by
    obtain ⟨h₁,h₂⟩ := together hp he hb (v 0) y hz (τ 0)
    exact differential (q:=fun w : CLoops 1 => w 0) (x:=move 0 z τ v)
      (differentiableAt_const (mk b y)) (differentiable_apply 0 _) h₁.safe h₂.safe a
  have hr (v : Spaces 1) : ∃ K, ∀ z ∈ rotRect 1, ∀ τ, ‖G (move 0 z τ v)‖ ≤ K * g τ := by
    refine ⟨total P (expense P ε b (v 0) y) a,fun z hz τ => ?_⟩
    obtain ⟨h₁,h₂⟩ := together hp he hb (v 0) y hz (τ 0)
    have hc : 0 ≤ expense P ε b (v 0) y := le_max_of_le_left (bill_pos _ he _ _)
    exact decay hp a hc (le_add_of_nonneg_right (abs_nonneg _)) _ _ h₁ h₂
  have h := (deform 0 G hd hg hr hk).2
  rw [← jointEnergyFirstIntegral_one_eq,totalAt,← hv.integral_comp' (data P ε y a b)]
  have hx (x : PowerCounting.Loops 1) :
      vacuumPolarizationIntegrand P ε (pack b y) (x 0) a.1 a.2 = G (fun i => cv (x i)) := by
    unfold G
    rw [← cv_cons,vpC_cv]
    rfl
  simp_rw [hx]
  rw [h,pow_one]
  rfl

def tensor (k : CVec) (a : Duo) :=
  dotC k k * (Minkowski.metric a.1 a.2:ℂ) - k a.1 * k a.2

theorem original (hp : Regulated P) (y : Space) (a : Duo) (hb : |b| < P.m/2) :
    totalAt P 0 y a b = I * (vacuumPolarizationLoop P (Minkowski.dot (pack b y) (pack b y)):ℂ) *
      tensor (mk b y) a := by
  let r := pack b y
  have hq : -(4 * P.m^2) < Minkowski.dot r r := by
    have h := pow_lt_pow_left₀ (hb.trans (half_lt_self hp.hm)) (abs_nonneg _) (show 2 ≠ 0 by decide)
    rw [sq_abs] at h
    have he : Minkowski.dot r r = -(b^2) + sq3 y := by
      simp [r,pack,Minkowski.dot_eq,sq3,Fin.sum_univ_three,pow_two,
        show (Fin.cons b y : Vec) 2 = y 1 from rfl,show (Fin.cons b y : Vec) 3 = y 2 from rfl]
      ring
    rw [he]
    linarith [sq3_nonneg y,sq_nonneg P.m]
  have h := tendsto_energyFirstIntegral_vacuumPolarizationIntegrand
    hp.hm hp.h₁ hp.h₂ hp.ha hp.hb hq a.1 a.2
  have e := tendsto_nhds_unique (zero_limit hp y a (on_real hb))
    (h.congr' (show _ =ᶠ[𝓝[>] (0:ℝ)] fun ε => totalAt P ε y a b from by
      filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
      exact rotate hp he _ _ hb))
  rw [e,tensor,← cv_cons,dotC_cv]
  simp only [r,pack,cv,ofReal_mul,ofReal_sub]
end
end QED.ChainPilot.Marked.Coil.Tube
end
