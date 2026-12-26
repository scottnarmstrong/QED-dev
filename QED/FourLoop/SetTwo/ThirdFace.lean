/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.ThirdMass
public import QED.FourLoop.SetTwo.SameFoldCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound on the extra photon valid at every nonnegative invariant
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology QED.Chain QED.Polylog
namespace QED.ChainPilot.Same.Third
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.Chain.ChainB QED.TwoLoop.UnitVPLink
open QFT.Corner (J inside)

variable {a b q T m s t x : ℝ}

open Spectral

/-- No endpoint assumption on the Euclidean invariant. -/
theorem covers (hq : 0 < q) : ∃ x ∈ J, setCKQ x = q := by
  let u := √(q^2+4*q)
  have hu : u^2 = q^2+4*q := sq_sqrt (by positivity)
  have hp : q < u := by nlinarith [show 0 ≤ u from sqrt_nonneg _]
  have he : u < q+2 := by nlinarith
  refine ⟨(u-q)/2,⟨by linarith,by linarith⟩,?_⟩
  rw [setCKQ,div_eq_iff (by linarith : 1-(u-q)/2 ≠ 0)]
  nlinarith

variable (R : PV)
def pol (q : ℝ) := piHat q + (R.c * piHat (q/R.a) + R.d * piHat (q/R.b))

theorem at_shell (x : ℝ) : pol R (setCKQ x) = R.pol x := by rw [R.pol_eq]; rfl

theorem pol_zero : pol R 0 = 0 := by
  have h : piHat 0 = 0 := by simp [piHat]
  simp [pol,h]

theorem soft_heavy (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b) :
    pol R q ^ 2 * (1 - q*photonD a b q) ≤ √q * (16*a+64/√b) := by
  rcases hq.eq_or_lt with he|hp
  · simp [← he,pol_zero]
  obtain ⟨x,hx,rfl⟩ := covers hp
  have h : 1-setCKQ x*photonD a b (setCKQ x) =
      a^2 / (setCKQ x+a^2) + setCKQ x/(setCKQ x+b^2) := by
    rw [photonD]
    field_simp
    ring
  rw [at_shell,h]
  obtain ⟨hn,hp'⟩ := R.pol_bounds hx
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hp' 2) (by positivity :
    0 ≤ a^2 / (setCKQ x+a^2) + setCKQ x/(setCKQ x+b^2))).trans ?_
  rw [mul_add, mul_add (√_)]
  exact add_le_add (ir hx ha) (uv hx hb)

/-- Keep the squared insertion fixed while varying the regulator exponent.
The effective single insertion has n=2, and the doubly marked line has n=3. -/
def line (n : ℕ) (a b q : ℝ) := pol R q ^ 2 * (q * photonD a b q)^n / q

theorem correction (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    0 ≤ line R n a b q - line R (n+1) a b q ∧
    line R n a b q - line R (n+1) a b q ≤ (16*a+64/√b)/√q := by
  obtain ⟨h₀,h₁⟩ := photonD_bounds ha hab hq.le
  have h := sub_nonneg.mpr h₁
  rw [line,line,pow_succ _ n,← sub_div,
    show ∀ u v w : ℝ, u*v-u*(v*w) = u*(1-w)*v from fun _ _ _ => by ring]
  refine ⟨by positivity, ?_⟩
  apply (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) h)
    (pow_le_one₀ h₀ h₁)).trans (soft_heavy R hq.le ha (ha.trans_le hab))) hq.le).trans_eq
  rw [div_eq_div_iff hq.ne' (Real.sqrt_pos.mpr hq).ne']
  nlinarith only [congrArg (· * (16*a+64/√b)) (sq_sqrt hq.le)]

end
end QED.ChainPilot.Same.Third
end
