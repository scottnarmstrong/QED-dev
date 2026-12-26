/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.PackedMoment
public import QED.FourLoop.Quadrature.EtaCert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer polynomials with checked endpoint cancellations
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

abbrev J := Ioo (0:ℝ) 1
def μ := volume.restrict J

def D : ℤ := 9*10^50
theorem Dpos : 0 < (D:ℝ) := by norm_num [D]

theorem evaluation (p : List ℤ) {x : ℝ} (hx : x ∈ J) :
    |ev p x| ≤ (Packed.mass p:ℝ) := by
  induction p with
  | nil => simp [ev,Packed.mass]
  | cons a p ih =>
    rw [ev,Packed.mass,Int.cast_add,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_pos hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2.le).trans ih

def bot : ℕ → List ℤ → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, a::p => decide (a = 0) && bot n p

theorem cancel {p : List ℤ} {m : ℕ} (hc : bot m p = true) {x : ℝ} (hx : x ∈ J) :
    |ev p x| ≤ (Packed.mass p:ℝ)*x^m := by
  induction m generalizing p with
  | zero => simpa using evaluation p hx
  | succ m ih =>
    cases p with
    | nil => simp [ev,Packed.mass]
    | cons a p =>
      simp only [bot,Bool.and_eq_true,decide_eq_true_eq] at hc
      rw [hc.1,ev,Int.cast_zero,zero_add,abs_mul,abs_of_pos hx.1,Packed.mass,abs_zero,zero_add]
      refine (mul_le_mul_of_nonneg_left (ih hc.2) hx.1.le).trans_eq ?_
      ring

def lower (p : List ℤ) (m : ℕ) (r : ℤ) : Bool := bot m p && decide (Packed.mass p ≤ r)

theorem lower_sound {p : List ℤ} {m : ℕ} {r : ℤ} (h : lower p m r = true)
    {x : ℝ} (hx : x ∈ J) : |ev p x| ≤ (r:ℝ)*x^m := by
  simp only [lower,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (cancel h.1 hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h.2)
    (pow_nonneg hx.1.le _))

def dX : List ℤ → List ℤ
  | [] => []
  | _::p => plus p (0::dX p)

theorem differentiate (p : List ℤ) (x : ℝ) : HasDerivAt (ev p) (ev (dX p) x) x := by
  induction p with
  | nil => simpa [ev,dX] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    rw [show ev (a::p) = fun s => (a:ℝ) + s * ev p s by rfl,dX,ev_plus,ev]
    simpa using ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)

/-- The normalized value carried by a coefficient list. -/
def val (p : List ℤ) (x : ℝ) := ev p x / D

theorem val_deriv (p : List ℤ) (x : ℝ) : HasDerivAt (val p) (val (dX p) x) x :=
  (differentiate p x).div_const _

theorem val_cont (p : List ℤ) : Continuous (val p) := continuous_iff_continuousAt.mpr
  fun x => (val_deriv p x).continuousAt

end
end QFT.Corner
end
