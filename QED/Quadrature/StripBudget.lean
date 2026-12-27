/-
Released under Apache 2.0.
-/
module

public import QED.Quadrature.StripTail
public import QED.Quadrature.EllipseRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The error of an iterated quadrature in three variables

The first variable runs over the real line and is treated by the trapezoid rule, the second and the
third run over finitely many intervals (panels) and are treated by rules for functions holomorphic
in ellipses. The panels and rules of the second variable may depend on the first node, those of the
third variable on the first two nodes. All constants are parameters.

* `finiteRule_eq`: the trapezoid sum as a sum over the integers `-K, ..., J`.
* `Panel`: an interval with a rule and an ellipse; `Panel.sum`, `Panel.error`.
* `iterated_error`: the errors of three nested sums, for arbitrary finite sums.
* `budget`: the complete error.
-/

@[expose] public section

open MeasureTheory
open scoped Real
namespace QED.Quadrature.Strip
noncomputable section
open Ellipse (Holomorphic joukowski affine Rule ruleError)

/-- The negative integers `-(n + 1)`. -/
def negative : ℕ ↪ ℤ := ⟨fun n => -((n : ℤ) + 1), fun a b h => by
  have : -((a : ℤ) + 1) = -((b : ℤ) + 1) := h
  omega⟩

theorem negative_apply (n : ℕ) : negative n = -((n : ℤ) + 1) := rfl

/-- The trapezoid sum as a sum over an interval of integers. -/
theorem finiteRule_eq (f : ℂ → ℂ) (s : ℝ) (K J : ℕ) :
    finiteRule f s K J = s * ∑ k ∈ Finset.Icc (-(K : ℤ)) J, f ((s * k : ℝ) : ℂ) := by
  have e : Finset.Icc (-(K : ℤ)) J = (Finset.range (J + 1)).map Nat.castEmbedding ∪
      (Finset.range K).map negative := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_map, Finset.mem_range,
      Nat.castEmbedding_apply, negative_apply]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases le_or_gt 0 k with h | h
      · exact Or.inl ⟨k.toNat, by omega, by omega⟩
      · exact Or.inr ⟨(-k - 1).toNat, by omega, by omega⟩
    · rintro (⟨n, h, rfl⟩ | ⟨n, h, rfl⟩) <;> omega
  have d : Disjoint ((Finset.range (J + 1)).map (Nat.castEmbedding (R := ℤ)))
      ((Finset.range K).map negative) := by
    rw [Finset.disjoint_left]
    intro k h₁ h₂
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply,
      negative_apply] at h₁ h₂
    obtain ⟨n, -, rfl⟩ := h₁
    obtain ⟨m, -, h⟩ := h₂
    omega
  rw [e, Finset.sum_union d, Finset.sum_map, Finset.sum_map, finiteRule]
  congr 2
  refine Finset.sum_congr rfl fun n _ => congrArg f ?_
  rw [negative_apply]
  push_cast; ring

/-! ### Panels -/

/-- An interval `[α, β]` with a rule on `[-1, 1]` and the parameter `ρ` of an ellipse. The rule has
`n` nodes, the total weight `W`, and the defects `η` for the first `N` Chebyshev polynomials. -/
structure Panel where
  α : ℝ
  β : ℝ
  ρ : ℝ
  n : ℕ
  x : Fin n → ℝ
  w : Fin n → ℝ
  N : ℕ
  η : ℕ → ℝ
  W : ℝ

/-- The conditions on a panel. -/
structure Panel.Valid (p : Panel) : Prop where
  le : p.α ≤ p.β
  one_lt : 1 < p.ρ
  rule : Rule Finset.univ p.x p.w p.N p.η p.W

/-- The nodes in `[α, β]`. -/
def Panel.node (p : Panel) (i : Fin p.n) : ℝ := (p.α + p.β) / 2 + (p.β - p.α) / 2 * p.x i
/-- The weights for `[α, β]`. -/
def Panel.weight (p : Panel) (i : Fin p.n) : ℝ := (p.β - p.α) / 2 * p.w i
/-- The rule on the panel. -/
def Panel.sum (p : Panel) (f : ℝ → ℂ) : ℂ := ∑ i, (p.weight i : ℂ) * f (p.node i)
/-- The error of the rule on the panel, for a bound `1` on the boundary of the ellipse. -/
def Panel.error (p : Panel) : ℝ := (p.β - p.α) / 2 * ruleError p.ρ p.N p.η p.W

/-- The hypotheses on a function on a panel: it is holomorphic in the ellipse about the panel,
continuous up to the boundary, and at most `B` on the boundary of the ellipse. -/
structure Panel.Good (p : Panel) (f : ℂ → ℂ) (B : ℝ) : Prop where
  holo : Holomorphic (fun z => f (affine p.α p.β z)) p.ρ
  bound : ∀ z : ℂ, ‖z‖ = p.ρ → ‖f (affine p.α p.β (joukowski z))‖ ≤ B

theorem Panel.sum_error {p : Panel} (h : p.Valid) {f : ℂ → ℂ} {B : ℝ} (hf : p.Good f B) :
    ‖p.sum (fun t => f t) - ∫ t in p.α..p.β, f t‖ ≤ B * p.error := by
  refine (Ellipse.rule_error_interval h.rule h.one_lt h.le hf.holo hf.bound).trans (le_of_eq ?_)
  rw [Panel.error]; ring

/-- The nodes of a panel lie in the interval. -/
theorem Panel.node_mem {p : Panel} (h : p.Valid) (i : Fin p.n) : p.node i ∈ Set.Icc p.α p.β :=
  Ellipse.affine_mem h.le (h.rule.mem i (Finset.mem_univ i))

/-- The rule over several panels. -/
theorem panels_error {P : Type*} {S : Finset P} {p : P → Panel} (h : ∀ q ∈ S, (p q).Valid)
    {f : P → ℂ → ℂ} {B : P → ℝ} (hf : ∀ q ∈ S, (p q).Good (f q) (B q)) :
    ‖∑ q ∈ S, (p q).sum (fun t => f q t) - ∑ q ∈ S, ∫ t in (p q).α..(p q).β, f q t‖ ≤
      ∑ q ∈ S, B q * (p q).error := by
  rw [← Finset.sum_sub_distrib]
  exact norm_sum_le_of_le _ fun q hq => Panel.sum_error (h q hq) (hf q hq)

/-! ### Nested sums -/

/-- A weighted sum of values with errors. -/
theorem sum_error {ι : Type*} {S : Finset ι} {u : ι → ℝ} {a b : ι → ℂ} {e : ι → ℝ}
    (h : ∀ i ∈ S, ‖a i - b i‖ ≤ e i) :
    ‖∑ i ∈ S, (u i : ℂ) * a i - ∑ i ∈ S, (u i : ℂ) * b i‖ ≤ ∑ i ∈ S, |u i| * e i := by
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

/-- **Three nested sums.** The numbers `inner k` stand for the integral over the last two variables,
`middle k i` for the integral over the last variable, and `value k i` for the last sum. -/
theorem iterated_error {κ : Type*} {ι : κ → Type*} {S : Finset κ} {R : ∀ k, Finset (ι k)}
    {total : ℂ} {inner : κ → ℂ} {middle value : ∀ k, ι k → ℂ} {s e : ℝ}
    {u : ∀ k, ι k → ℝ} {e₂ : κ → ℝ} {e₃ : ∀ k, ι k → ℝ}
    (hs : 0 ≤ s) (h₁ : ‖(s : ℂ) * ∑ k ∈ S, inner k - total‖ ≤ e)
    (h₂ : ∀ k ∈ S, ‖∑ i ∈ R k, (u k i : ℂ) * middle k i - inner k‖ ≤ e₂ k)
    (h₃ : ∀ k ∈ S, ∀ i ∈ R k, ‖value k i - middle k i‖ ≤ e₃ k i) :
    ‖(s : ℂ) * ∑ k ∈ S, ∑ i ∈ R k, (u k i : ℂ) * value k i - total‖ ≤
      e + s * ∑ k ∈ S, (e₂ k + ∑ i ∈ R k, |u k i| * e₃ k i) := by
  have h : ‖∑ k ∈ S, ∑ i ∈ R k, (u k i : ℂ) * value k i - ∑ k ∈ S, inner k‖ ≤
      ∑ k ∈ S, (e₂ k + ∑ i ∈ R k, |u k i| * e₃ k i) := by
    rw [← Finset.sum_sub_distrib]
    refine norm_sum_le_of_le _ fun k hk => ?_
    rw [add_comm (e₂ k)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (sum_error (h₃ k hk)) (h₂ k hk))
  have e₀ : (s : ℂ) * ∑ k ∈ S, ∑ i ∈ R k, (u k i : ℂ) * value k i - total =
      ((s : ℂ) * ∑ k ∈ S, inner k - total) +
        s * (∑ k ∈ S, ∑ i ∈ R k, (u k i : ℂ) * value k i - ∑ k ∈ S, inner k) := by ring
  rw [e₀]
  refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left h hs

/-! ### The complete error -/

/-- **The error of the iterated rule.** The function `F` of the first variable has the hypotheses of
the trapezoid rule, with step `s`, the points `-K s, ..., J s`, and the bounds `g`, `g'` of the two
tails. At the point `k s` it is the sum over the panels `p k q`, `q ∈ P k`, of the integrals of the
functions `f k q`. At the node `i` of such a panel the value of `f k q` is the sum over the panels
`p' k q i r`, `r ∈ P' k q i`, of the integrals of the functions `f' k q i r`. The numbers `B` and
`B'` bound these functions on the ellipses. The number `value`, which is computed, differs from the
threefold sum by at most `δ`. -/
theorem budget {F : ℂ → ℂ} {a : ℝ} {G : ℝ → ℝ} (h : StripBound F a G) (ha : 0 < a) {s : ℝ}
    (hs : 0 < s) {K J : ℕ} {g g' : ℝ → ℝ}
    (anti : AntitoneOn g (Set.Ici (s * J))) (int : IntegrableOn g (Set.Ioi (s * J)))
    (hg : ∀ x ∈ Set.Ioi (s * J), ‖F (x : ℝ)‖ ≤ g x)
    (anti' : AntitoneOn g' (Set.Ici (s * K))) (int' : IntegrableOn g' (Set.Ioi (s * K)))
    (hg' : ∀ x ∈ Set.Ioi (s * K), ‖F ((-x : ℝ) : ℂ)‖ ≤ g' x)
    -- the second variable
    {P : ℤ → Type*} {S : ∀ k, Finset (P k)} {p : ∀ k, P k → Panel} {f : ∀ k, P k → ℂ → ℂ}
    {B : ∀ k, P k → ℝ}
    (valid : ∀ k ∈ Finset.Icc (-(K : ℤ)) J, ∀ q ∈ S k, (p k q).Valid)
    (good : ∀ k ∈ Finset.Icc (-(K : ℤ)) J, ∀ q ∈ S k, (p k q).Good (f k q) (B k q))
    (second : ∀ k ∈ Finset.Icc (-(K : ℤ)) J,
      F ((s * k : ℝ) : ℂ) = ∑ q ∈ S k, ∫ t in (p k q).α..(p k q).β, f k q t)
    -- the third variable
    {P' : ∀ k q, Fin (p k q).n → Type*} {S' : ∀ k q i, Finset (P' k q i)}
    {p' : ∀ k q i, P' k q i → Panel} {f' : ∀ k q i, P' k q i → ℂ → ℂ} {B' : ∀ k q i, P' k q i → ℝ}
    (valid' : ∀ k ∈ Finset.Icc (-(K : ℤ)) J, ∀ q ∈ S k, ∀ i, ∀ r ∈ S' k q i, (p' k q i r).Valid)
    (good' : ∀ k ∈ Finset.Icc (-(K : ℤ)) J, ∀ q ∈ S k, ∀ i, ∀ r ∈ S' k q i,
      (p' k q i r).Good (f' k q i r) (B' k q i r))
    (third : ∀ k ∈ Finset.Icc (-(K : ℤ)) J, ∀ q ∈ S k, ∀ i, f k q ((p k q).node i) =
      ∑ r ∈ S' k q i, ∫ t in (p' k q i r).α..(p' k q i r).β, f' k q i r t)
    -- the computed number
    {value : ℂ} {δ : ℝ} (computed : ‖value - (s : ℂ) * ∑ k ∈ Finset.Icc (-(K : ℤ)) J,
      ∑ q ∈ S k, ∑ i, ((p k q).weight i : ℂ) *
        ∑ r ∈ S' k q i, (p' k q i r).sum fun t => f' k q i r t‖ ≤ δ) :
    ‖value - ∫ x : ℝ, F x‖ ≤ δ + (2 * (∫ x, G x) / (Real.exp (2 * π * a / s) - 1) +
      (∫ x in Set.Ioi (s * J), g x) + (∫ x in Set.Ioi (s * K), g' x) +
        s * ∑ k ∈ Finset.Icc (-(K : ℤ)) J, ∑ q ∈ S k, (B k q * (p k q).error +
          ∑ i, |(p k q).weight i| * ∑ r ∈ S' k q i, B' k q i r * (p' k q i r).error)) := by
  have first := finite_error h ha hs anti int hg anti' int' hg'
  rw [finiteRule_eq] at first
  have key := iterated_error (ι := fun k => Σ q, Fin (p k q).n)
    (R := fun k => (S k).sigma fun _ => Finset.univ)
    (u := fun k i => (p k i.1).weight i.2)
    (middle := fun k i => f k i.1 ((p k i.1).node i.2))
    (value := fun k i => ∑ r ∈ S' k i.1 i.2, (p' k i.1 i.2 r).sum fun t => f' k i.1 i.2 r t)
    (e₂ := fun k => ∑ q ∈ S k, B k q * (p k q).error)
    (e₃ := fun k i => ∑ r ∈ S' k i.1 i.2, B' k i.1 i.2 r * (p' k i.1 i.2 r).error) hs.le first
    (fun k hk => by
      rw [Finset.sum_sigma, second k hk]
      exact panels_error (valid k hk) (good k hk))
    (fun k hk i hi => by
      have hq := (Finset.mem_sigma.mp hi).1
      rw [third k hk i.1 hq i.2]
      exact panels_error (valid' k hk i.1 hq i.2) (good' k hk i.1 hq i.2))
  simp only [Finset.sum_sigma, ← Finset.sum_add_distrib] at key
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add computed key)

end
end QED.Quadrature.Strip
end
