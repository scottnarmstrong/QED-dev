/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerForm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single check for a rational coefficient with an apparent pole
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def precision : ℝ := 1/10^35
def fee : ℝ := 1/10^34

def localCheck (m : ℕ) (r : Rows) (q p s : List ℤ) :=
  (legal m r && decide (cost r ≤ 10^6)) && (residue r q p s).test m (81*10^64)

theorem localSound {r : Rows} {m : ℕ} {q p s : List ℤ} (h : localCheck m r q p s = true)
    {z : ℝ} (hz : z ∈ J) :
    |meaning source z r - ev q z * (val p z + c*val s z)| ≤ precision*z^m := by
  simp only [localCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₀ := propagated h.1.1 hz
  have hl : (cost r:ℝ) ≤ 10^6 := by exact_mod_cast h.1.2
  have hv := (residue_rep r q p s).sound h.2 hz
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hv
  have h₁ : |meaning approx z r - ev q z * (val p z + c*val s z)| ≤ 1/10^36*z^m := by
    refine le_of_mul_le_mul_left (hv.trans_eq ?_) (pow_pos Dpos 2)
    norm_num [D]
    ring
  have h₂ := h₀.trans (mul_le_mul_of_nonneg_right hl (by have := tol_pos;have := hz.1;positivity))
  refine (abs_sub_le _ (meaning approx z r) _).trans ((add_le_add h₂ h₁).trans ?_)
  norm_num [precision,tol]
  linarith [pow_nonneg hz.1.le m]

structure Poly where
  p : List ℤ
  q : List ℤ

def Poly.eval (f : Poly) (z : ℝ) := val f.p z + val f.q z * log z

def Poly.good (f : Poly) := decide (Packed.mass f.p ≤ 16 * D) && decide (Packed.mass f.q ≤ 16 * D)

structure Piece where
  pole : ℕ
  den : List ℤ
  r : Rows
  t : Rows
  poly : Poly

def Piece.check (a : Piece) :=
  (a.poly.good && localCheck a.pole a.r a.den a.poly.p a.poly.q) &&
    localCheck a.pole a.t a.den a.poly.q []

def Piece.Shows (a : Piece) (f : ℝ → ℝ) :=
  ∀ z ∈ J, f z * ev a.den z = meaning source z a.r + log (z/2) * meaning source z a.t

def Piece.Positive (a : Piece) := ∀ z ∈ J, z^a.pole ≤ ev a.den z

end
end QFT.Corner
end
