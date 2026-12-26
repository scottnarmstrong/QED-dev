/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicFixedMove
import all QED.FourLoop.SetOne.CubicMain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One spectral mass, including at a coincident regulator
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
open Sample
open QED.TwoLoop.UnitLLink QED.TwoLoop.UnitVPLink
open QED.TwoLoop.UnitSCLimit

/-- Continuous transverse plus counterterm kernel. The charge term is an
integral, including at `t = (p/m)²` and `t = (q/m)²`. At a coincident pole
one cannot substitute directly in the partial fractions. -/
def host (P : Params) (p q t : ℝ) :=
  let a := p/P.m
  let b := q/P.m
  main P p q t + ladderDeltaOne 1 a b * charge a b t -
    scMassCt a b * vpInsertW t (a^2) (b^2) +
    kerRe P (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (uSF P) p q t

variable {P : Params} {p q T : ℝ}

theorem host_continuous (hm : 0 < P.m) (hp : 0 < p) (hpq : p < q) (ht : 0 < T) :
    ContinuousAt (host P p q) T := by
  have hq := hp.trans hpq
  have ha := div_pos hp hm
  have hb := pow_le_pow_left₀ ha.le (div_le_div_of_nonneg_right hpq.le hm.le) 2
  have hI : ContinuousAt (main P p q) T := by
    refine tendsto_finsetSum (f := fun i => single P i p q) Finset.univ ?_
    intro i _
    exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul (continuousAt_uBDT P i hm hp hq ht)))
  have hS : ContinuousAt
      (kerRe P (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (uSF P) p q) T := by
    exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul (continuousAt_const.add (continuousAt_sum_uSF P hm hp hq ht))))
  exact ((hI.add (continuousAt_const.mul
    (continuousAt_integral_regKernel (sq_pos_of_pos ha) hb ht))).sub
    (continuousAt_const.mul (continuousAt_vpInsertW (sq_pos_of_pos ha) hb ht))).add hS

theorem host_feyn (he : P.e ≠ 0) (hm : 0 < P.m) (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (ha : (p/P.m)^2 ≠ T) (hb : (q/P.m)^2 ≠ T) :
    host P p q T = kerRe P (uBDT P) (uCBC P) (uSF P) p q T := by
  have e : kerNorm P (cbVPKer P p q T) =
      ladderDeltaOne 1 (p/P.m) (q/P.m) * charge (p/P.m) (q/P.m) T :=
    normalized_cbVPKer_eq_ladderDeltaOne he hm hp hpq ht ha hb
  rw [kerRe_feyn_eq_main_add_share,kerRe_main_eq_groups P he hm hp (hp.trans hpq)]
  dsimp only [host,main]
  rw [twelve,← e]
  simp only [single,ladKer,xKer,scOutKer,scInKer,kerNorm_add]
  ring

/-- Above threshold the three-loop sum already includes the cancellation
of the longitudinal parts. Its almost-everywhere representative is `host`. -/
theorem host_original (he : P.e ≠ 0) (hm : 0 < P.m) (hp : 0 < p) (hpq : p < q) (ht : 4 ≤ T)
    (ha : (p/P.m)^2 ≠ T) (hb : (q/P.m)^2 ≠ T) :
    host P p q T = setCKerRe P (uBD P) p q T := by
  exact (host_feyn he hm hp hpq (lt_of_lt_of_le (by norm_num) ht) ha hb).trans
    (setCKerRe_eq_feyn_ge he hm (isKKCancelGe P he hm) hp hpq ht).symm

/-- Finite-regulator identity. The two samples at the regulator masses
use the continuous values of the one-insertion response. -/
theorem pullback (he : P.e ≠ 0) (hm : 0 < P.m) (hp : 0 < p) (hpq : p < q) (ht : 0 < T)
    (ha : (p/P.m)^2 ≠ T) (hb : (q/P.m)^2 ≠ T) :
    kernel P p q T = extra ((p/P.m)^2) ((q/P.m)^2) T (host P p q) := by
  have hm' := main_pullback P he hm hp hpq ht ha hb
  have hA := div_pos hp hm
  have hB := div_lt_div_of_pos_right hpq hm
  obtain ⟨hv,hs⟩ := shares_move hm hp hpq ht ha hb
  have e : host P p q = fun t =>
      main P p q t + ladderDeltaOne 1 (p/P.m) (q/P.m) * charge (p/P.m) (q/P.m) t -
      scMassCt (p/P.m) (q/P.m) * vpInsertW t ((p/P.m)^2) ((q/P.m)^2) +
      ((oneLoopF2 P.m p - oneLoopF2 P.m q) * seShellSlope (vpPhotonT P.m p q t) P.m / 2 -
        dVm P.m p q * seShellVal (vpPhotonT P.m p q t) P.m) := by
    funext t
    simp only [host,kerRe_uSF_eq P he hm hp (hp.trans hpq)]
  rw [all_twelve P he, e]
  simp only [extra_add,extra_sub,extra_div,extra_mul,
    charge_move hA hB ht ha hb,mass_move hA hB ht ha hb,hm',hv,hs,subtractions]
  ring

end
end QED.ChainPilot.Cubic
end
