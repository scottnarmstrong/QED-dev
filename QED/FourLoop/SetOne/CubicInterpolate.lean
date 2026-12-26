/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetOne.CubicLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integrable majorant from four spectral samples
-/

@[expose] public section
open Real Set MeasureTheory Filter Topology
namespace QED.ChainPilot.Cubic
noncomputable section
open QED.ChainProof.SetCK QED.ChainProof.SetCRegDisp
open QED.TwoLoop.UnitVPLink (photonD)
open QED.WickModel (Params)
namespace Sample

/-- A value and a derivative at each of two positive arguments give at
most two double poles as functions of the spectral mass squared. -/
def Shape (f : ℝ → ℝ) : Prop :=
  ∃ s t A B C D : ℝ, 0 < s ∧ 0 < t ∧
    ∀ c : ℝ, 0 < c → f c = (A * (s+c) + B) / (s+c)^2 - (C * (t+c) + D) / (t+c)^2

private def w₀ (n x : ℝ) := -(x-n-1)*(x-n-2)*(x-n-3)/6
private def w₁ (n x : ℝ) := (x-n)*(x-n-2)*(x-n-3)/2
private def w₂ (n x : ℝ) := -(x-n)*(x-n-1)*(x-n-3)/2
private def w₃ (n x : ℝ) := (x-n)*(x-n-1)*(x-n-2)/6

private def weight (s t c : ℝ) := (s+c)^2 * (t+c)^2

private def polynomial (s t A B C D x : ℝ) :=
  (A*(s+x)+B)*(t+x)^2 - (C*(t+x)+D)*(s+x)^2

private theorem samples (s t A B C D n x : ℝ) :
    let F := polynomial s t A B C D
    F x = w₀ n x * F n + w₁ n x * F (n+1) + w₂ n x * F (n+2) + w₃ n x * F (n+3) := by
  intro F
  have h (a b c d : ℝ) :
      let g := fun y => a*y^3 + b*y^2 + c*y + d
      g x = w₀ n x * g n + w₁ n x * g (n+1) + w₂ n x * g (n+2) + w₃ n x * g (n+3) := by
    simp only [w₀,w₁,w₂,w₃]
    ring
  have e : F = fun y => (A-C)*y^3 +
      (2*t*A+s*A+B-2*s*C-t*C-D)*y^2 +
      (t^2*A+2*t*(s*A+B)-s^2*C-2*s*(t*C+D))*y +
      ((s*A+B)*t^2-(t*C+D)*s^2) := by
    funext y
    dsimp only [F,polynomial]
    ring
  rw [e]
  exact h _ _ _ _

private def size (d y : ℝ) := (1+y/d)^2

private theorem width {d s x y : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hy : 0 < y) (hx : d ≤ x) : (s+y)^2 ≤ size d y * (s+x)^2 := by
  have hx0 := hd.trans_le hx
  have h : s+y ≤ (1+y/d)*(s+x) := by
    rw [add_mul, one_mul]
    have h₁ : y ≤ y/d*(s+x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      exact mul_le_mul_of_nonneg_left (hx.trans (le_add_of_nonneg_left hs.le)) hy.le
    exact add_le_add (le_add_of_nonneg_right hx0.le) h₁
  simpa only [size,mul_pow] using pow_le_pow_left₀ (by positivity) h 2

private theorem piece {d s t x y : ℝ} (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (hy : 0 < y) (hx : d ≤ x) {w K : ℝ} (hw : ‖w‖ ≤ K) (v : ℝ) :
    ‖w * (weight s t y * v)‖ ≤ weight s t x * ((K * size d y ^ 2) * ‖v‖) := by
  have hy' : 0 ≤ weight s t y := by unfold weight; positivity
  have h : weight s t y ≤ size d y^2 * weight s t x := by
    refine (mul_le_mul (width hd hs hy hx) (width hd ht hy hx)
      (sq_nonneg _) (by unfold size; positivity)).trans_eq ?_
    unfold weight
    ring
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hy']
  refine (mul_le_mul hw (mul_le_mul_of_nonneg_right h (norm_nonneg v))
    (mul_nonneg hy' (norm_nonneg _)) ((norm_nonneg _).trans hw)).trans_eq ?_
  ring

theorem Shape.continuousAt {f : ℝ → ℝ} (hf : Shape f) {c : ℝ} (hc : 0 < c) :
    ContinuousAt f c := by
  obtain ⟨s,t,A,B,C,D,hs,ht,h⟩ := hf
  have he : f =ᶠ[𝓝 c] fun x =>
      (A*(s+x)+B)/(s+x)^2 - (C*(t+x)+D)/(t+x)^2 :=
    (eventually_gt_nhds hc).mono h
  refine ContinuousAt.congr ?_ he.symm
  fun_prop (disch := positivity)

/-- Four fixed integrable samples control every mass in a positive compact interval.
The constants depend on the interval and the sample positions alone. -/
theorem majorant {d r n : ℝ} (hd : 0 < d) (hn : 0 < n) :
    ∃ a b c e : ℝ, ∀ f : ℝ → ℝ, Shape f → ∀ x ∈ Icc d r,
    ‖f x‖ ≤ a*‖f n‖ + b*‖f (n+1)‖ + c*‖f (n+2)‖ + e*‖f (n+3)‖ := by
  have hC (w : ℝ → ℝ) (hw : Continuous w) :=
    (isCompact_Icc (a := d) (b := r)).exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨k₀,h₀⟩ := hC (w₀ n) (by unfold w₀; fun_prop)
  obtain ⟨k₁,h₁⟩ := hC (w₁ n) (by unfold w₁; fun_prop)
  obtain ⟨k₂,h₂⟩ := hC (w₂ n) (by unfold w₂; fun_prop)
  obtain ⟨k₃,h₃⟩ := hC (w₃ n) (by unfold w₃; fun_prop)
  refine ⟨k₀*size d n^2,k₁*size d (n+1)^2,k₂*size d (n+2)^2,k₃*size d (n+3)^2,?_⟩
  rintro f ⟨s,t,A,B,C,D,hs,ht,hf⟩ x hx
  have hx' := hd.trans_le hx.1
  have h (y : ℝ) (hy : 0 < y) : polynomial s t A B C D y = weight s t y * f y := by
    rw [hf y hy,weight,polynomial]
    field_simp
  have he := samples s t A B C D n x
  dsimp only at he
  rw [h x hx',h n hn,h (n+1) (by positivity),h (n+2) (by positivity),
    h (n+3) (by positivity)] at he
  have hw : 0 < weight s t x := by unfold weight; positivity
  apply (mul_le_mul_iff_right₀ hw).mp
  rw [← Real.norm_of_nonneg hw.le,← norm_mul,he,Real.norm_of_nonneg hw.le,
    mul_add,mul_add,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  · exact piece hd hs ht hn hx.1 (h₀ x hx) _
  · exact piece hd hs ht (by positivity) hx.1 (h₁ x hx) _
  · exact piece hd hs ht (by positivity) hx.1 (h₂ x hx) _
  · exact piece hd hs ht (by positivity) hx.1 (h₃ x hx) _

end Sample

end
end QED.ChainPilot.Cubic
end
