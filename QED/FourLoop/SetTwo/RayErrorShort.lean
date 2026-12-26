/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwo.RayErrorSlope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Linear control near zero momentum before and after photon dressing
-/

@[expose] public section

open MeasureTheory Filter Topology Set QED.WickModel
open scoped Real
open QED.Graded QED.GradedProof.RPi4
open QED.GradedProof.VP2
namespace QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
noncomputable section

variable {P : Params} {m s x y a b r C : ℝ}
variable {F : Type} [Fintype F] [DecidableEq F] {Φ : Lepton.Flavors F} {rep : F → F}

open QED.OrderNine QED.GradedProof QED.ChainProof QED.ChainProof.SetANestedAt
open QED.ChainProof.SetAPauli
open QED.ChainPilot.KS (Physical)

theorem inside (hp : Fermions P) (hC : 0 < C) :
    ∀ᶠ p in photons, ∀ x ∈ Icc 0 2, ∀ y ∈ Icc 0 2,
      |error (atPair P p) x - error (atPair P p) y| ≤ C*|x-y| := by
  have hk := factor_pos hp
  have hm := hp.hm
  let A := P.m^2
  have hA : 0 < A := by positivity
  have hy : ∀ x ∈ Icc (0:ℝ) 2, A*x ∈ Icc 0 (A*2) := fun x hx =>
    ⟨mul_nonneg hA.le hx.1, mul_le_mul_of_nonneg_left hx.2 hA.le⟩
  filter_upwards [hp.physical, small_on hp.config (show 0 < A*2 by positivity)
    (div_pos hC (mul_pos hk hA))] with p hx h
  intro x h1 y h2
  rw [real_error hx h1.1, real_error hx h2.1, ← mul_sub, ← Complex.sub_re, abs_mul,
    abs_of_pos (show 0 < factor (atPair P p) from hk)]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (h _ (hy x h1) _ (hy y h2))) hk.le).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos hA]
  field_simp

theorem short (hp : Fermions P) (hC : 0 < C) :
    ∀ᶠ p in photons, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |error (atPair P p) x| ≤ C*x ∧ |deriv (error (atPair P p)) x| ≤ C := by
  filter_upwards [hp.physical, inside hp hC] with p hx h
  intro x hx0 hx1
  have hx2 : x ∈ Icc (0:ℝ) 2 := ⟨hx0.le,by linarith⟩
  constructor
  · have hz : error (atPair P p) 0 = 0 := by
      rw [real_error hx le_rfl, mul_zero, at_zero (fermions hx.toRegulated).config]
      simp
    simpa only [hz,sub_zero,abs_of_pos hx0] using h x hx2 0 ⟨le_rfl, by norm_num⟩
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' hC.le
  filter_upwards [lt_mem_nhds hx0,gt_mem_nhds (show x < 2 by linarith)] with z hz hz2
  simp only [Real.norm_eq_abs]
  exact h z ⟨hz.le,hz2.le⟩ x hx2

theorem unit_control (hp : Fermions P) (hC : 0 < C) :
    ∀ᶠ p in photons, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |photonError (atPair P p) x| ≤ C ∧ x * |deriv (photonError (atPair P p)) x| ≤ 2*C := by
  filter_upwards [short hp hC,rate hp hC] with p h he
  intro x hx hx1
  let X := atPair P p
  obtain ⟨h₀,h₁⟩ := bound (lo X) (hi X) hx
  obtain ⟨hv,hd⟩ := h x hx hx1
  rw [insert_eq]
  constructor
  · rw [insert,ite_eq_left hx,abs_mul]
    refine (mul_le_mul hv h₀ (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  rw [(he.derivative _ _ hx).deriv]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hx.le).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul hd h₀ (abs_nonneg _) hC.le)
      (mul_le_mul hv h₁ (abs_nonneg _) (by positivity))) hx.le).trans_eq ?_
  field_simp
  ring
end
end QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine.SpectralLift.Damped.Ray
end
