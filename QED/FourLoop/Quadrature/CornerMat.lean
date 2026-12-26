/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.CornerMoment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two rows of the moment matrix
-/

@[expose] public section
open Real Set Filter Topology MeasureTheory QFT.IntSeries
namespace QFT.Corner
noncomputable section

def Fits (p : Poly) := p.p.length ≤ 160 ∧ p.q.length ≤ 160
def H (p : Poly) (j : ℕ) : ℤ := w 0 j p.p - w 1 j p.q
def G (p : Poly) (j : ℕ) : ℤ := 2*w 2 j p.q - w 1 j p.p

theorem plain {p : Poly} (hp : Fits p) {j : ℕ} (hj : j ≤ 160) :
    Has μ (fun z => z^j * p.eval z) ((H p j:ℝ) / U) := by
  have h₀ := log_power (j:=j) (k:=0) p.p (by have := hp.1;omega) (by decide)
  have h₁ := log_power (j:=j) (k:=1) p.q (by have := hp.2;omega) (by decide)
  refine ((h₀.sub h₁).div D).eq (fun z => ?_) ?_
  · simp only [Poly.eval,val,pow_zero,pow_one]; ring
  · simp only [U,H,Nat.factorial]
    push_cast
    ring

theorem extra {p : Poly} (hp : Fits p) {j : ℕ} (hj : j ≤ 160) :
    Has μ (fun z => z^j * p.eval z * log z) ((G p j:ℝ) / U) := by
  have h₁ := log_power (j:=j) (k:=1) p.p (by have := hp.1;omega) (by decide)
  have h₂ := log_power (j:=j) (k:=2) p.q (by have := hp.2;omega) (by decide)
  refine ((h₂.sub h₁).div D).eq (fun z => ?_) ?_
  · simp only [Poly.eval,val,pow_one]; ring
  · simp only [U,G,Nat.factorial]
    push_cast
    ring

theorem no_log {p : List ℤ} {j : ℕ} (hj : j+p.length ≤ 320) :
    Has μ (fun z => z^j * ev p z) ((w 0 j p:ℝ) / M) := by
  simpa only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_mul] using
    log_power (j:=j) (k:=0) p hj (by decide)

theorem with_log {p : List ℤ} {j : ℕ} (hj : j+p.length ≤ 320) :
    Has μ (fun z => z^j * ev p z * log z) (-(w 1 j p:ℝ) / M) := by
  refine ((log_power (j:=j) (k:=1) p hj (by decide)).mul (-1)).eq (fun z => ?_) ?_
  · ring
  · simp [neg_div]

end
end QFT.Corner
end
