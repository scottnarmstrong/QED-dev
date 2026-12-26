/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.EtaHalf
public import QED.FourLoop.Quadrature.PackedMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rational polynomial for two integrals with the same geometric error
-/

@[expose] public section
open Real MeasureTheory Set Filter Topology QFT.IntSeries QED.Polylog
namespace QFT.MomentBounds
noncomputable section

/-- For zeta values take `alt` true. For polylogarithms at one half use false. -/
def arg (alt : Bool) : List ℤ := if alt then [1,-1] else [0,1]

def poly (alt : Bool) : ℕ → List ℤ
  | 0 => []
  | m+1 => plus [2^m] (times (arg alt) (poly alt m))

def kernel (alt : Bool) (k : ℕ) (s : ℝ) :=
  s^k * exp (-s) / (2 - ev (arg alt) (exp (-s)))

theorem arg_mem (alt : Bool) {u : ℝ} (hu : 0 < u) (hv : u < 1) :
    0 ≤ ev (arg alt) u ∧ ev (arg alt) u ≤ 1 := by
  cases alt <;> simp [arg,ev] <;> constructor <;> linarith

theorem evaluate (alt : Bool) (m : ℕ) (u : ℝ) :
    (2 - ev (arg alt) u) * ev (poly alt m) u = 2^m - ev (arg alt) u ^ m := by
  induction m with
  | zero => simp [poly,ev]
  | succ m ih =>
    rw [poly,ev_plus,ev_times,ev,ev,pow_succ,pow_succ]
    push_cast
    linarith only [congrArg (ev (arg alt) u * ·) ih]

theorem size (alt : Bool) (m : ℕ) : (poly alt m).length ≤ 2*m := by
  have l : (arg alt).length = 2 := by cases alt <;> rfl
  have h (p : List ℤ) (a : ℤ) : (plus [a] p).length ≤ p.length + 1 ∧
      (plus [a] p).length ≤ max 1 p.length := by
    cases p <;> simp [plus]
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [poly]
    have ht := len_times (arg alt) (poly alt m)
    rw [l] at ht
    exact (h _ _).2.trans (by omega)

theorem height (alt : Bool) (m : ℕ) : Packed.mass (poly alt m) ≤ 3^m := by
  have h : Packed.mass (arg alt) ≤ 2 := by cases alt <;> norm_num [arg,Packed.mass]
  induction m with
  | zero => simp [poly,Packed.mass]
  | succ m ih =>
    rw [poly]
    refine (Packed.subadditive _ _).trans ?_
    have hx := (Packed.submultiplicative _ _).trans
      (mul_le_mul h ih (Packed.nonneg _) (by norm_num))
    simp only [Packed.mass,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^m),add_zero]
    rw [pow_succ]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) (by norm_num : (2:ℤ) ≤ 3) m]

def packEval (alt : Bool) (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | m+1 => 2^m + Packed.pack c (arg alt) * packEval alt c m

theorem pack_eval (alt : Bool) (c : ℤ) (m : ℕ) :
    Packed.pack c (poly alt m) = packEval alt c m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [poly,Packed.pack_plus,Packed.pack_times,ih,packEval]
    simp [Packed.pack]

end
end QFT.MomentBounds
end
