/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.DilVal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Values of functions with a parameter

`Slope D t₀`: the functions `D t` have values near `t₀`, differentiable at `t₀`, and the derivative
of the values is the value of the pointwise derivative. This property passes to finite sums and to
products with differentiable numbers. By the uniqueness of values the derivative of the values is
the value of any function that agrees with the pointwise derivative (`Slope.hasDerivAt`).
-/

@[expose] public section

open Filter Topology Set

namespace QED.DimReg.DilVal

variable {ι : Type*} [Fintype ι]

/-- The derivative of the values is the value of the pointwise derivative. -/
def Slope (D : ℝ → (ι → ℝ) → ℂ) (t₀ : ℝ) : Prop :=
  ∃ (D' : (ι → ℝ) → ℂ) (v : ℝ → ℂ) (v' : ℂ), (∀ᶠ t in 𝓝 t₀, HasVal (D t) (v t)) ∧
    (∀ x ∈ orth ι, HasDerivAt (fun t => D t x) (D' x) t₀) ∧ HasVal D' v' ∧ HasDerivAt v v' t₀

namespace Slope

variable {D D₁ : ℝ → (ι → ℝ) → ℂ} {t₀ : ℝ}

theorem zero : Slope (fun _ (_ : ι → ℝ) => 0) t₀ :=
  ⟨fun _ => 0, fun _ => 0, 0, .of_forall fun _ => .zero, fun _ _ => hasDerivAt_const _ _,
    .zero, hasDerivAt_const _ _⟩

theorem add (h : Slope D t₀) (h₁ : Slope D₁ t₀) : Slope (fun t x => D t x + D₁ t x) t₀ := by
  obtain ⟨D', v, v', a, b, c, e⟩ := h
  obtain ⟨D₁', v₁, v₁', a₁, b₁, c₁, e₁⟩ := h₁
  exact ⟨_, _, _, (a.and a₁).mono fun t ht => ht.1.add ht.2,
    fun x hx => (b x hx).fun_add (b₁ x hx), c.add c₁, e.fun_add e₁⟩

theorem mul {c : ℝ → ℂ} {c' : ℂ} (hc : HasDerivAt c c' t₀) (h : Slope D t₀) :
    Slope (fun t x => c t * D t x) t₀ := by
  obtain ⟨D', v, v', a, b, e, f⟩ := h
  exact ⟨_, _, _, a.mono fun t ht => ht.const_mul (c t), fun x hx => hc.fun_mul (b x hx),
    (a.self_of_nhds.const_mul c').add (e.const_mul (c t₀)), hc.fun_mul f⟩

theorem congr (h : Slope D t₀) (e : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ orth ι, D t x = D₁ t x) :
    Slope D₁ t₀ := by
  obtain ⟨D', v, v', a, b, c, f⟩ := h
  refine ⟨D', v, v', (a.and e).mono fun t ht => ht.1.congr ht.2, fun x hx => ?_, c, f⟩
  exact (b x hx).congr_of_eventuallyEq (e.mono fun t ht => (ht x hx).symm)

theorem finset_sum {β : Type*} (s : Finset β) {D : β → ℝ → (ι → ℝ) → ℂ}
    (h : ∀ i ∈ s, Slope (D i) t₀) : Slope (fun t x => ∑ i ∈ s, D i t x) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem list_sum {β : Type*} (l : List β) {D : β → ℝ → (ι → ℝ) → ℂ}
    (h : ∀ i ∈ l, Slope (D i) t₀) : Slope (fun t x => (l.map fun i => D i t x).sum) t₀ := by
  induction l with
  | nil => simpa using zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

/-- **The derivative of the values.** -/
theorem hasDerivAt (h : Slope D t₀) {u : ℝ → ℂ} (hu : ∀ᶠ t in 𝓝 t₀, HasVal (D t) (u t))
    {G : (ι → ℝ) → ℂ} (hG : ∀ x ∈ orth ι, HasDerivAt (fun t => D t x) (G x) t₀) {w : ℂ}
    (hw : HasVal G w) : HasDerivAt u w t₀ := by
  obtain ⟨D', v, v', a, b, c, f⟩ := h
  have h1 : v' = w := c.unique (hw.congr fun x hx => (hG x hx).unique (b x hx))
  rw [← h1]
  exact f.congr_of_eventuallyEq ((a.and hu).mono fun t ht => ht.2.unique ht.1)

end Slope

end QED.DimReg.DilVal
