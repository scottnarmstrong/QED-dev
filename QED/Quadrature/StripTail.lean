/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.StripTrapezoid
public import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The trapezoid rule on the line with finitely many points

* `tail_bound`: a sum over equidistant points beyond `T` is at most the integral of a decreasing
  bound from `T` on.
* `finiteRule`: the trapezoid sum over the points `-K s, ..., J s`.
* `finite_error`: its distance to the integral, for a function with the hypotheses of
  `StripBound` and decreasing bounds for the two tails on the real line.
-/

@[expose] public section

open MeasureTheory Set Finset
open scoped Real
namespace QED.Quadrature.Strip
noncomputable section

/-- **The sum of a tail** is at most the integral of a decreasing bound. -/
theorem tail_bound {g : ℝ → ℝ} {T s : ℝ} (hs : 0 < s) (anti : AntitoneOn g (Set.Ici T))
    (int : IntegrableOn g (Set.Ioi T)) (nonneg : ∀ x ∈ Set.Ioi T, 0 ≤ g x) {c : ℕ → ℂ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ g (T + s * (n + 1))) :
    Summable c ∧ ‖s * ∑' n, c n‖ ≤ ∫ x in Set.Ioi T, g x := by
  set F : ℝ → ℝ := fun x => g (T + s * x) with hF
  have mem {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) : T + s * x ∈ Set.Ici T := by
    have := mul_nonneg hs.le hx
    simpa using this
  have mem' {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) : T + s * x ∈ Set.Ioi T := by
    have := mul_pos hs hx
    simpa using this
  have a : AntitoneOn F (Set.Ici 0) := fun x hx y hy hxy =>
    anti (mem hx) (mem hy) (by linarith [mul_le_mul_of_nonneg_left hxy hs.le])
  have shift : IntegrableOn (fun x => g (T + x)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), g (T + x) = ∫ x in Set.Ioi T, g x := by
    have m := measurePreserving_add_left volume T
    have e : MeasurableEmbedding fun x : ℝ => T + x := measurableEmbedding_addLeft T
    have p : (fun x : ℝ => T + x) ⁻¹' Set.Ioi T = Set.Ioi 0 := by ext x; simp
    constructor
    · have := (m.integrableOn_comp_preimage e (f := g) (s := Set.Ioi T)).mpr int
      rwa [p] at this
    · have := m.setIntegral_preimage_emb e g (Set.Ioi T)
      rwa [p] at this
  have i : IntegrableOn F (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun x => g (T + x)) 0 hs).mpr
      (by simpa using shift.1)
    exact this
  have v : ∫ x in Set.Ioi (0 : ℝ), F x = s⁻¹ * ∫ x in Set.Ioi T, g x := by
    have := integral_comp_mul_left_Ioi (fun x => g (T + x)) 0 hs
    rw [mul_zero, shift.2, smul_eq_mul] at this
    exact this
  have p : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ F x := fun x hx => nonneg _ (mem' hx)
  have sF : Summable fun n : ℕ => F (n + 1 : ℕ) :=
    (summable_nat_add_iff 1).mpr (a.summable_of_integrableOn_Ioi_zero i p)
  have hc' (n : ℕ) : ‖c n‖ ≤ F (n + 1 : ℕ) := by simpa [hF] using hc n
  refine ⟨Summable.of_norm_bounded sF hc', ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have h := (tsum_of_norm_bounded sF.hasSum hc').trans (a.tsum_add_one_le_integral i p)
  rw [v] at h
  calc s * ‖∑' n, c n‖ ≤ s * (s⁻¹ * ∫ x in Set.Ioi T, g x) := mul_le_mul_of_nonneg_left h hs.le
    _ = _ := mul_inv_cancel_left₀ hs.ne' _

/-- The trapezoid sum with step `s` over the points `-K s, ..., J s`. -/
def finiteRule (f : ℂ → ℂ) (s : ℝ) (K J : ℕ) : ℂ :=
  s * (∑ n ∈ range (J + 1), f ((s * n : ℝ) : ℂ) + ∑ n ∈ range K, f ((-(s * (n + 1)) : ℝ) : ℂ))

variable {f : ℂ → ℂ} {a : ℝ} {G : ℝ → ℝ}

/-- **The trapezoid rule with finitely many points.** The function `g` bounds `f` on the real line
beyond `J s`, and `g'` bounds `f (-x)` for `x` beyond `K s`. -/
theorem finite_error (h : StripBound f a G) (ha : 0 < a) {s : ℝ} (hs : 0 < s) {K J : ℕ}
    {g g' : ℝ → ℝ} (anti : AntitoneOn g (Set.Ici (s * J))) (int : IntegrableOn g (Set.Ioi (s * J)))
    (hg : ∀ x ∈ Set.Ioi (s * J), ‖f (x : ℝ)‖ ≤ g x)
    (anti' : AntitoneOn g' (Set.Ici (s * K))) (int' : IntegrableOn g' (Set.Ioi (s * K)))
    (hg' : ∀ x ∈ Set.Ioi (s * K), ‖f ((-x : ℝ) : ℂ)‖ ≤ g' x) :
    ‖finiteRule f s K J - ∫ x : ℝ, f x‖ ≤ 2 * (∫ x, G x) / (Real.exp (2 * π * a / s) - 1) +
      (∫ x in Set.Ioi (s * J), g x) + ∫ x in Set.Ioi (s * K), g' x := by
  have beyond (N n : ℕ) : s * N + s * (n + 1) ∈ Set.Ioi (s * N : ℝ) := by
    have : 0 < s * ((n : ℝ) + 1) := by positivity
    simpa using this
  obtain ⟨s₁, b₁⟩ := tail_bound hs anti int (fun x hx => (norm_nonneg _).trans (hg x hx))
    (c := fun n : ℕ => f ((s * ((n + (J + 1) : ℕ) : ℝ) : ℝ) : ℂ)) fun n => by
      convert hg _ (beyond J n) using 4
      push_cast; ring
  obtain ⟨s₂, b₂⟩ := tail_bound hs anti' int' (fun x hx => (norm_nonneg _).trans (hg' x hx))
    (c := fun n : ℕ => f ((-(s * (((n + K : ℕ) : ℝ) + 1)) : ℝ) : ℂ)) fun n => by
      convert hg' _ (beyond K n) using 4
      push_cast; ring
  have t₁ := (summable_nat_add_iff (f := fun n : ℕ => f ((s * n : ℝ) : ℂ)) (J + 1)).mp s₁
  have t₂ := (summable_nat_add_iff (f := fun n : ℕ => f ((-(s * (n + 1)) : ℝ) : ℂ)) K).mp s₂
  have e : ∑' n : ℤ, f ((s * n : ℝ) : ℂ) =
      ∑' n : ℕ, f ((s * n : ℝ) : ℂ) + ∑' n : ℕ, f ((-(s * (n + 1)) : ℝ) : ℂ) :=
    (HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => f ((s * n : ℝ) : ℂ))
      (by simpa using t₁.hasSum) (by
        convert t₂.hasSum using 4
        push_cast; ring)).tsum_eq
  have key := trapezoid_error h ha hs
  rw [e, ← t₁.sum_add_tsum_nat_add (J + 1), ← t₂.sum_add_tsum_nat_add K] at key
  set A := ∑' n : ℕ, f ((s * ((n + (J + 1) : ℕ) : ℝ) : ℝ) : ℂ)
  set B := ∑' n : ℕ, f ((-(s * (((n + K : ℕ) : ℝ) + 1)) : ℝ) : ℂ)
  set X := ∑ n ∈ range (J + 1), f ((s * n : ℝ) : ℂ)
  set Y := ∑ n ∈ range K, f ((-(s * (n + 1)) : ℝ) : ℂ)
  have e' : finiteRule f s K J - ∫ x : ℝ, f x =
      (s * (X + A + (Y + B)) - ∫ x : ℝ, f x) - s * A - s * B := by rw [finiteRule]; ring
  rw [e']
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add key b₁)) b₂)

end
end QED.Quadrature.Strip
end
