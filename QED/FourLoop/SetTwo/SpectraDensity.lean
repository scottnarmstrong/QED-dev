/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.SpectraPosition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The real Stieltjes transform equals the mass-scaled subtracted polarization
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Panel.Photon
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}
open QFT.Fold.Extension QFT.Fold
open QFT.Corner (J μ square inside)
open QED.ChainPilot.Same.Folded
open Tube (strip turn totalAt tensor)
open QED.ChainPilot.KS (Physical)
variable {k : CVec} {y : Space} {b : ℝ}
open QED.Chain QED.Chain.ChainB QED.ChainProof.HCValue QED.TwoLoop.UnitVPLink

def pv (hp : Regulated P) : Same.PV where
  a := P.M₁^2/P.m^2
  b := P.M₂^2/P.m^2
  c := P.c₁
  d := P.c₂
  ha := (one_le_div (sq_pos_of_pos hp.hm)).mpr (pow_le_pow_left₀ hp.hm.le hp.h₁.le _)
  hb := (one_le_div (sq_pos_of_pos hp.hm)).mpr (pow_le_pow_left₀ hp.hm.le hp.h₂.le _)
  charge := hp.ha
  mass := by
    have hm := hp.hm
    field_simp
    linarith [hp.hb]

theorem suitable (hp : Regulated P) :
    Suitable (profileAt P) (1 + (|P.c₁| * 1 + |P.c₂| * 1)) := signed_profile (pv hp)

theorem transform_real (hp : Regulated P) {q : ℝ} (hq : 0 ≤ q) :
    transform (profileAt P) q =
      piHat q + (P.c₁*piHat (q/(P.M₁^2/P.m^2)) + P.c₂*piHat (q/(P.M₂^2/P.m^2))) := by
  have hh := (bubble_has le_rfl hq).add (((bubble_has (pv hp).ha hq).mul P.c₁).add
    ((bubble_has (pv hp).hb hq).mul P.c₂))
  simp only [pv,div_one] at hh
  refine (hh.eq (g:=QFT.Fold.integrand (profileAt P) q) ?_ rfl).2
  intro x
  unfold QFT.Fold.integrand profileAt
  ring

theorem spec {M q : ℝ} (hm : 0 < M) (hq : 0 ≤ q) :
    specJ M q = piHat (q/M^2) := by
  have he := specJ_mul_sq hm.ne' M (q/M^2)
  rw [show M^2 * (q/M^2) = q by field_simp,div_self hm.ne'] at he
  rw [he,specJ_one_eq_piHat ((by norm_num : (-4:ℝ) < 0).trans_le (by positivity))]

theorem scaled (hp : Physical P) (hd : QED.OrderNine.lower P D)
    {s : ℝ} (hs : 0 ≤ s) :
    transform (profileAt P) (s/P.m^2) = KS.bubble P P s := by
  have ha := hp.chain hd
  have ht : 0 ≤ s/P.m^2 := by positivity
  have he := sum_specJ_mul_sq ha (s/P.m^2)
  have hm := hp.hm
  change (∑ f, P.loopCoeff f * specJ (P.mass f) (P.m^2 * (s/P.m^2))) =
    KS.bubble P P s at he
  rw [← he,Fin.sum_univ_three,show P.m^2*(s/P.m^2) = s by field_simp]
  simp only [Params.loopCoeff, Params.mass, Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [transform_real hp.toRegulated ht,spec hm hs,spec (hm.trans hp.h₁) hs,
    spec (hm.trans hp.h₂) hs,show s/P.m^2/(P.M₁^2/P.m^2) = s/P.M₁^2 by field_simp,
    show s/P.m^2/(P.M₂^2/P.m^2) = s/P.M₂^2 by field_simp]
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Photon
end
