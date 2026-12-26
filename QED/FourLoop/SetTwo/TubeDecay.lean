/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.TubeIdentity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integrable fifth-power bound uniform in the prescription
-/

@[expose] public section
open MeasureTheory Filter Topology Complex QED.WickModel
open QED.ChainProof.RepsIntBB QED.PowerCounting
open QED.OrderNine QED.TwoLoop QED.TwoLoop.Bridge
open QED.ChainPilot.Mixed (Piece Duo Id)
namespace QED.ChainPilot.Marked.Coil.Tube
noncomputable section
variable {P : Params} {D : Ct} {z : ℂ} {m ε : ℝ}

variable {r K : ℝ} {A B : CVec}

structure Charge (P : Params) (ε r K : ℝ) (v : CVec) : Prop where
  safe : Safe P ε v
  num : 1 + ‖v‖ ≤ K * r
  inv : ∀ f, ‖(denC (P.mass f) ε v)⁻¹‖ ≤ K * r⁻¹^2

theorem Charge.mono {K' : ℝ} (h : Charge P ε r K A) (hk : K ≤ K') (hr : 0 < r) :
    Charge P ε r K' A :=
  ⟨h.safe,h.num.trans (mul_le_mul_of_nonneg_right hk hr.le),
    fun f => (h.inv f).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))⟩

def traceCost (K : ℝ) :=
  4 * ((4 * gammaBound * (4 * K)) * gammaBound *
    (4 * gammaBound * (4 * K)) * gammaBound)

def bound (P : Params) (K : ℝ) (a : Duo) :=
  traceCost K + (‖(P.m:ℂ)^2‖ + 1) * ‖traceT2 a.1 a.2‖

theorem trace_nn (hK : 0 ≤ K) : 0 ≤ traceCost K := by
  have h := gammaBound_nonneg
  unfold traceCost
  positivity

theorem bound_ge (P : Params) (hK : 0 ≤ K) (a : Duo) :
    ‖traceT2 a.1 a.2‖ ≤ bound P K a := by
  unfold bound
  linarith [trace_nn hK,mul_nonneg (norm_nonneg ((P.m:ℂ)^2)) (norm_nonneg (traceT2 a.1 a.2))]

theorem trace_le (a : Duo) (hA : Charge P ε r K A) (hB : Charge P ε r K B) (hr : 1 ≤ r) :
    ‖numerator P A B a‖ * (r⁻¹*r⁻¹) ≤ bound P K a := by
  have h (v : CVec) (u : Charge P ε r K v) (i : Id) : ‖v i‖ ≤ K*r :=
    (norm_le_pi_norm v _).trans ((le_add_of_nonneg_left zero_le_one).trans u.num)
  have ht := norm_traceT0_le A B (h A hA) (h B hB) a.1 a.2
  have e : ‖traceT0 A B a.1 a.2‖ ≤ traceCost K * r^2 := ht.trans_eq (by unfold traceCost;ring)
  have hr' : 0 < r := by linarith
  rw [← sq,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hb := mul_le_mul_of_nonneg_left (show 1 ≤ r^2 from one_le_pow₀ hr)
    (mul_nonneg (norm_nonneg ((P.m:ℂ)^2)) (norm_nonneg (traceT2 a.1 a.2)))
  unfold bound
  linarith [mul_nonneg (norm_nonneg (traceT2 a.1 a.2)) (sq_nonneg r)]

def price (K L X : ℝ) :=
  L * (1+X) * (3*K^4 + X*K^5) + 2*L*K^3

def fee (P : Params) (K : ℝ) (a : Duo) (f : Fin 3) :=
  ‖(P.loopCoeff f:ℂ) * (diff P f)^2‖ * (price K (bound P K a) ‖diff P f‖ * 2)

def total (P : Params) (K : ℝ) (a : Duo) := ‖vpConst P‖ * ∑ f, fee P K a f

theorem decay (hp : Regulated P) (a : Duo) (hK : 0 ≤ K) (hr : 1 ≤ r) (k q : CVec)
    (hA : Charge P ε r K (q+k)) (hB : Charge P ε r K q) :
    ‖vpC {P with ε} k q a.1 a.2‖ ≤ total P K a * (r^5)⁻¹ := by
  have hs := bound_ge P hK a
  have hr' := inv_pos.mpr (zero_lt_one.trans_le hr)
  have hu := inv_le_one_of_one_le₀ hr
  rw [cancellation hp k q hA.safe hB.safe,norm_mul,total,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [norm_mul,fee,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold rem
  refine (norm_pvR_le hr' hr' hu hu hK ((norm_nonneg _).trans hs) (norm_nonneg _)
    (hA.inv 0) (hA.inv f) (hB.inv 0) (hB.inv f) (trace_le a hA hB hr) hs le_rfl).trans_eq ?_
  rw [inv_pow,← two_mul,← mul_assoc]
  rfl
end
end QED.ChainPilot.Marked.Coil.Tube
end
