/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Statement.KsStieltjes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Partial fractions for the mixed polarization vertex integral
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QED.Polylog QED.Chain
namespace QED.ChainPilot.KS
noncomputable section

def lin (u : ℝ) := (5*u^2+22*u+5)/(9*u)
def aRes (u : ℝ) := (5*u^2+22*u+5)/(9*(1-u^2))
def bRes (u : ℝ) := (u^2+4*u+1)/(3*(1+u)^2)
def bConst (u : ℝ) := (1+u)^2/(3*u)
def bPole (u : ℝ) := 4*u/(3*(1+u)^2)

def inner (u : ℝ) :=
  lin u - 5/18 +
    aRes u * (u^2*(log (1+u)-log u) - u⁻¹^2 * log (1+u)) +
  (bConst u - 1/12 - bPole u * (π^2/6) -
    bRes u * (u^2*(π^2/6 + log u^2/2 + Li₂ (-u)) - u⁻¹^2 * Li₂ (-u)))

def rationalPart (u y : ℝ) :=
  lin u - 5/9*y +
    aRes u * (u^2*(1/(u+y)) - u⁻¹^2*(1/(u⁻¹+y)))

def logPart (u y : ℝ) :=
  bConst u * -log y - 1/3 * (y * -log y) - bPole u * (-log y/(1-y)) -
    bRes u * (u^2 * (-log y/(u+y)) + u⁻¹^2 * (-log y/(u⁻¹+y)))

theorem inner_eval {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Value (fun y => rationalPart u y + logPart u y) (inner u) := by
  have h := hu.1
  have h' := inv_pos.mpr h
  have ha := ((value_const (lin u)).sub (value_id.times (5/9))).add
    ((((value_resolvent h).times (u^2)).sub
      ((value_resolvent h').times (u⁻¹^2))).times (aRes u))
  have hb := (((value_log.times (bConst u)).sub (value_ylog.times (1/3))).sub
    (value_log_div.times (bPole u))).sub
    ((((value_st h).times (u^2)).add ((value_st h').times (u⁻¹^2))).times (bRes u))
  apply (ha.add hb).congr (fun _ _ => rfl)
  have hl : log (1+u⁻¹) - log u⁻¹ = log (1+u) := by
    rw [← log_div (by positivity : 1 + u⁻¹ ≠ 0) h'.ne',show (1+u⁻¹)/u⁻¹ = 1+u by field_simp;ring]
  rw [hl,(st_pair hu).1,(st_pair hu).2]
  unfold inner
  ring

theorem kernel_eq {u x : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    setAKer (ksDelta u) x = x^2 * (1-x) / ((u+(1-x))*(u⁻¹+(1-x))) := by
  have h0 := hu.1
  have h1 : 0 < 1-ksDelta u^2 := by
    obtain ⟨ha,hb⟩ := ksDelta_mem hu
    nlinarith
  have hc : 4/(1-ksDelta u^2) = (1+u)^2/u := by
    rw [div_eq_div_iff h1.ne' h0.ne']
    unfold ksDelta
    field_simp
    ring
  unfold setAKer
  rw [hc]
  congr 1
  field_simp
  ring

theorem inner_match {u x : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    rationalPart u (1-x) + logPart u (1-x) =
      setAKer (ksDelta u) x * piHat (x^2/(1-x)) := by
  rw [kernel_eq hu,piHat_photonVar hx]
  have hu0 := hu.1
  have hx0 := hx.1
  have hy : 0 < 1-x := sub_pos.mpr hx.2
  have ht : 0 < 1-u^2 := by nlinarith [hu.2]
  have hq : 0 < 1+u*(1-x) := by positivity
  have hz : 0 < u+1-x := by linarith
  unfold rationalPart logPart lin aRes bRes bConst bPole piHatX
  rw [sub_sub_cancel]
  field_simp
  ring

theorem inner_value {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Value (fun x => setAKer (ksDelta u) x * piHat (x^2/(1-x))) (inner u) :=
  (inner_eval hu).reflect.congr (fun _ hx => inner_match hu hx) rfl

end
end QED.ChainPilot.KS
end
