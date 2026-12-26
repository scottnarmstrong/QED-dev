/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerEntries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pole orders and uniform error contracts
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def flat : Atom → Bool
  | .one | .minus | .plus | .dilog | .negLi => true
  | _ => false

def allowed (m : ℕ) (a : Atom) := decide (m = 0) || (decide (m = 3) && flat a)

theorem flat_error {a : Atom} (ha : flat a = true) {z : ℝ} (hz : z ∈ J) :
    |source a z - val (table a) z| ≤ 3*tol*z^3 := by
  have ht : 0 < tol*z^3 := mul_pos tol_pos (pow_pos hz.1 _)
  cases a <;> simp only [flat,Bool.false_eq_true] at ha
  · rw [source,show table .one = [D] by rfl,val,ev,ev,mul_zero,add_zero,div_self Dpos.ne',
      sub_self,abs_zero];linarith
  · rw [source];linarith only [minus_accuracy hz,ht]
  · rw [source];linarith only [plus_accuracy hz,ht]
  · rw [source];linarith only [di_accuracy hz,ht]
  · rw [source];linarith only [neg_accuracy hz,ht]

theorem all_error (a : Atom) {z : ℝ} (hz : z ∈ J) :
    |source a z - val (table a) z| ≤ 3*tol := by
  by_cases ha : flat a = true
  · exact (flat_error ha hz).trans (mul_le_of_le_one_right
      (mul_nonneg (by norm_num) tol_pos.le) (pow_le_one₀ hz.1.le hz.2.le))
  cases a <;> simp only [flat,not_true_eq_false,Bool.false_eq_true] at ha
  · rw [source];linarith only [high_accuracy hz,tol_pos]
  · exact high_fit hi_defect (zero_of_head (by decide +kernel)) (fun _ => high_accuracy) hz
  · rw [source];linarith only [pi_close z,tol_pos]

theorem atom_error {a : Atom} {m : ℕ} (ha : allowed m a = true) {z : ℝ} (hz : z ∈ J) :
    |source a z - val (table a) z| ≤ 3*tol*z^m := by
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ha
  rcases ha with rfl | ⟨rfl,h⟩
  · rw [pow_zero,mul_one];exact all_error a hz
  · exact flat_error h hz

theorem fit_bound {p : List ℤ} {m : ℕ} (hp : Packed.mass p ≤ m*D)
    {z : ℝ} (hz : z ∈ J) : |val p z| ≤ m := by
  rw [val,abs_div,abs_of_pos Dpos,div_le_iff₀ Dpos]
  exact (evaluation p hz).trans (by exact_mod_cast hp)

theorem approx_le (a : Atom) {z : ℝ} (hz : z ∈ J) : |val (table a) z| ≤ 10 := by
  simpa only [Nat.cast_ofNat] using fit_bound (m:=10) (by simpa using table_mass a) hz

theorem source_le (a : Atom) {z : ℝ} (hz : z ∈ J) : |source a z| ≤ 11 := by
  have h : 3*tol ≤ 1 := by norm_num [tol]
  linarith only [all_error a hz,approx_le a hz,
    abs_sub_abs_le_abs_sub (source a z) (val (table a) z),h]

theorem product_error {a b : Atom} {m : ℕ} (ha : allowed m a = true) (hb : allowed m b = true)
    {z : ℝ} (hz : z ∈ J) :
    |source a z * source b z - val (table a) z * val (table b) z| ≤ 63*tol*z^m := by
  rw [show source a z * source b z - val (table a) z * val (table b) z =
    source a z*(source b z-val (table b) z) + (source a z-val (table a) z)*val (table b) z by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have ht := (abs_nonneg _).trans (atom_error ha hz)
  refine (add_le_add (mul_le_mul (source_le a hz) (atom_error hb hz) (abs_nonneg _)
    (by norm_num)) (mul_le_mul (atom_error ha hz) (approx_le b hz) (abs_nonneg _) ht)).trans_eq ?_
  ring

end
end QFT.Corner
end
