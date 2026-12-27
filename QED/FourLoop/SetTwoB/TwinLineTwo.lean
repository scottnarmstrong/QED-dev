/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinLineBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two derivatives of the ordinary line and their decay
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.WickModel (Params)
open QED.TwoLoop.UnitVPLink (photonD photonVar)
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray (Ready)
namespace QED.ChainPilot.Twin.Line
noncomputable section
open QED.ChainPilot.Marked.Coil.Panel.Ports
open Share (locus one two one_deriv two_deriv)
open Ward.Host (bareValue)
variable {a b c C K T s t x y p q N M A B U : ℝ} {P : Params}
variable {R S V : ℝ → ℝ}

theorem second_two (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    HasDerivAt (deriv (two a b))
      (((one a s + one b s)^2 + (one a s)^2 + (one b s)^2) * two a b s) s := by
  have h := (((one_deriv ha hs.le).add (one_deriv hb hs.le)).neg).mul (two_deriv ha hb hs.le)
  refine (h.congr_of_eventuallyEq (f₁:=deriv (two a b)) ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hs] with t ht
    exact (two_deriv ha hb ht.le).deriv
  simp only [Pi.neg_apply,Pi.add_apply]
  ring

theorem scaled_one (hx : 0 < x) (ha : x ≤ a) (hs : 0 < s) :
    one a s ≤ (1+x⁻¹)/(1+s) := by
  rw [le_div_iff₀ (by positivity),mul_add,mul_one,mul_comm _ s]
  linarith [Share.one_le hx ha hs.le,Share.one_times (hx.trans_le ha) hs.le]

theorem two_regular (ha : 0 < a) (hb : 0 < b) : Regular (two a b) := by
  let m := min a b
  have hm := lt_min ha hb
  have hm' : 0 < m := hm
  let K := 1+m⁻¹
  have hk : 0 < K := by unfold K;positivity
  have hx (s : ℝ) (hs : 0 < s) : 0 < two a b s ∧ two a b s ≤ (K/(1+s))^2 := by
    rw [two,sq]
    exact ⟨mul_pos (Share.one_pos ha hs.le) (Share.one_pos hb hs.le),
      mul_le_mul (scaled_one hm (min_le_left ..) hs) (scaled_one hm (min_le_right ..) hs)
        (Share.one_pos hb hs.le).le (by positivity)⟩
  refine ⟨(Share.two_bound hm (min_le_left ..) (min_le_right ..)).measurable,
    K^2 + 2*K^3 + 6*K^4,by positivity,
    fun _ hs => (two_deriv ha hb hs.le).differentiableAt,
    fun _ hs => (second_two ha hb hs).differentiableAt,?_,?_,?_⟩
  · intro s hs
    rw [abs_of_pos (hx s hs).1]
    refine (hx s hs).2.trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hk.le 3,sq_nonneg (K^2)])
      (by positivity)
  · intro s hs
    have hu := add_pos (Share.one_pos ha hs.le) (Share.one_pos hb hs.le)
    have ht : one a s + one b s ≤ 2*(K/(1+s)) :=
      (add_le_add (scaled_one hm (min_le_left ..) hs) (scaled_one hm (min_le_right ..) hs)).trans_eq
        (two_mul _).symm
    rw [(two_deriv ha hb hs.le).deriv,neg_mul,abs_neg,abs_of_pos (mul_pos hu (hx s hs).1)]
    refine (mul_le_mul ht (hx s hs).2 (hx s hs).1.le (by positivity)).trans ?_
    field_simp
    nlinarith [sq_nonneg (K^2)]
  intro s hs
  have hp := Share.one_pos ha hs.le
  have hq := Share.one_pos hb hs.le
  have hv := (hx s hs).1
  have hh : (one a s + one b s)^2 + (one a s)^2 + (one b s)^2 ≤ 6*(K/(1+s))^2 := by
    have hj : one a s ≤ K/(1+s) := scaled_one hm (min_le_left ..) hs
    have hl : one b s ≤ K/(1+s) := scaled_one hm (min_le_right ..) hs
    nlinarith [sq_le_sq₀ hp.le (by positivity : 0 ≤ K/(1+s)) |>.mpr hj,
      sq_le_sq₀ hq.le (by positivity : 0 ≤ K/(1+s)) |>.mpr hl,sq_nonneg (one a s-one b s)]
  rw [(second_two ha hb hs).deriv,abs_of_nonneg (by positivity)]
  refine (mul_le_mul hh (hx s hs).2 hv.le (by positivity)).trans ?_
  field_simp
  nlinarith [pow_nonneg hk.le 3]
end
end QED.ChainPilot.Twin.Line
end
