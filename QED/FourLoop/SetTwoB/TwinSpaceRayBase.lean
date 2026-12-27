/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceGoals
import QED.DimReg.TwoLoopBridgeLPChange
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Radial coordinates on the orthant and one closed radial integral

The orthant is a cone over the simplex. Along a ray the exponent and the two photon factors are
linear, so the radial integral of a linear function against them is a difference of resolvents and
of their derivatives.
-/

@[expose] public section

open Real Set MeasureTheory Filter Topology
open QED.ChainPilot.Marked.Coil.Panel.Ports.Single.TraceLine
open QED.Integration.Feynman (simplexPoint simplexSet)
namespace QED.ChainPilot.Twin.Space
noncomputable section

/-- **Radial coordinates on the orthant.** -/
theorem radial : Radial := by
  intro n f hf
  have ho : orthant (n + 1) = QED.DimReg.posOrthant (n + 1) := by
    ext p
    simp [orthant, QED.DimReg.posOrthant]
  have hs : simplexSet n =ᵐ[volume] QED.Integration.ChengWu.openSimplex n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine Eq.eventuallyEq ?_
      ext z
      have h := QED.Integration.Feynman.snoc_smul_mem_simplexSet_iff
        (t := 1 / 2) ⟨by norm_num, by norm_num⟩ z
      rw [QED.Integration.Feynman.snoc_mem_simplexSet_iff] at h
      rw [← h, QED.Integration.ChengWu.mem_openSimplex]
      norm_num
    · exact QED.Integration.ChengWu.simplexSet_ae_eq_openSimplex ⟨0, hn⟩
  rw [ho] at hf ⊢
  rw [QED.DimReg.LPChange.integral_posOrthant_eq_cone f hf, setIntegral_congr_set hs]
  refine integral_congr_ae (.of_forall fun z => integral_congr_ae (.of_forall fun r => ?_))
  simp only [Complex.real_smul, Complex.ofReal_pow]

namespace Ray
variable {A B E W H V a x b y c : ℝ} {n : ℕ}

/-- A power against one exponential. -/
theorem moment_int (hV : 0 < V) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * exp (-(V * r))) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ n * exp (-(V * r)) = n.factorial / V ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := V)
    (by positivity) hV
  simp only [add_sub_cancel_right, rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  have hv : ∫ r in Ioi (0 : ℝ), r ^ n * exp (-(V * r)) = n.factorial / V ^ (n + 1) := by
    rw [h, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, rpow_natCast, one_div,
      inv_pow]
    ring
  refine ⟨not_imp_comm.1 integral_undef ?_, hv⟩
  rw [hv]
  positivity

/-- A linear function against one exponential. -/
theorem linear_int (hV : 0 < V) (A B : ℝ) :
    IntegrableOn (fun r : ℝ => (r * A + B) * exp (-(V * r))) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), (r * A + B) * exp (-(V * r)) = A / V ^ 2 + B / V := by
  obtain ⟨h₁, v₁⟩ := moment_int hV 1
  obtain ⟨h₀, v₀⟩ := moment_int hV 0
  have he : (fun r : ℝ => (r * A + B) * exp (-(V * r))) =
      fun r => A * (r ^ 1 * exp (-(V * r))) + B * (r ^ 0 * exp (-(V * r))) := by
    funext r
    ring
  rw [he]
  refine ⟨(h₁.const_mul A).add (h₀.const_mul B), ?_⟩
  rw [integral_add (h₁.const_mul A) (h₀.const_mul B), integral_const_mul, integral_const_mul,
    v₁, v₀]
  norm_num [div_eq_mul_inv]

/-- The derivative of a resolvent difference. -/
theorem gap_deriv (ha : 0 < a) (hx : 0 < x) {s : ℝ} (hs : 0 ≤ s) :
    deriv (gap a x) s = -1 / (s + a) ^ 2 + 1 / (s + x) ^ 2 := by
  have h {c : ℝ} (hc : 0 < c) : HasDerivAt (fun s : ℝ => 1 / (s + c)) (-1 / (s + c) ^ 2) s := by
    simpa only [one_div] using ((hasDerivAt_id' s).add_const c).fun_inv
      (by positivity : s + c ≠ 0)
  have h' : HasDerivAt (gap a x) (-1 / (s + a) ^ 2 - -1 / (s + x) ^ 2) s := (h ha).sub (h hx)
  rw [h'.deriv]
  ring

/-- The pair of a derivative and a value at one mass of the other photon. -/
theorem node_gap (hE : 0 ≤ E) (hW : 0 < W) (hH : 0 < H) (ha : 0 < a) (hx : 0 < x) (hb : 0 < b)
    (A B : ℝ) : Frame.node A B E W H b (gap a x) =
      (A / (E + a * W + b * H) ^ 2 + B / (E + a * W + b * H)) -
        (A / (E + x * W + b * H) ^ 2 + B / (E + x * W + b * H)) := by
  have hs : 0 ≤ (E + b * H) / W := by positivity
  have h {c : ℝ} : (E + b * H) / W + c = (E + c * W + b * H) / W := by
    field_simp
    ring
  have h₁ : E + a * W + b * H ≠ 0 := by positivity
  have h₂ : E + x * W + b * H ≠ 0 := by positivity
  simp only [Frame.node]
  rw [gap_deriv ha hx hs, gap, h, h]
  field_simp
  ring

/-- **One ray.** The radial integral of a linear function against the exponential of the energy
and the two photon factors. -/
theorem closed (hE : 0 ≤ E) (hW : 0 < W) (hH : 0 < H) (ha : 0 < a) (hx : 0 < x) (hb : 0 < b)
    (hy : 0 < y) (c A B : ℝ) {g : ℝ → ℝ}
    (hg : ∀ r : ℝ, 0 < r → r ^ n * g r =
      c * ((r * A + B) * exp (-(r * E)) * (drop a x (r * W) * drop b y (r * H)))) :
    c * Frame.span A B E W H b y (gap a x) = ∫ r in Ioi (0 : ℝ), r ^ n * g r := by
  have h₁ := linear_int (V := E + a * W + b * H) (by positivity) A B
  have h₂ := linear_int (V := E + x * W + b * H) (by positivity) A B
  have h₃ := linear_int (V := E + a * W + y * H) (by positivity) A B
  have h₄ := linear_int (V := E + x * W + y * H) (by positivity) A B
  have hd := integral_sub (h₁.1.sub h₂.1) (h₃.1.sub h₄.1)
  simp only [Pi.sub_apply] at hd
  rw [setIntegral_congr_fun measurableSet_Ioi hg, integral_const_mul, Frame.span,
    node_gap hE hW hH ha hx hb, node_gap hE hW hH ha hx hy, ← h₁.2, ← h₂.2, ← h₃.2, ← h₄.2,
    ← integral_sub h₁.1 h₂.1, ← integral_sub h₃.1 h₄.1, ← hd]
  refine congrArg (c * ·) (integral_congr_ae (.of_forall fun r => ?_))
  have he (u v : ℝ) : exp (-((E + u * W + v * H) * r)) =
      exp (-(r * E)) * (exp (-(u * (r * W))) * exp (-(v * (r * H)))) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  simp only [he, drop]
  ring
end Ray
end
end QED.ChainPilot.Twin.Space
end
