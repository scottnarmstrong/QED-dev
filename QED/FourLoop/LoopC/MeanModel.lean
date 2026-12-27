/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.BaseMean
public import QED.DimReg.LineCheck
public import QED.FourLoop.LoopB.ModelWeights

/-!
# Group IV(c): a certificate for the convergence of a product of powers

The lines of IV(c) have nine different momenta: `k₁`, `k₃`, `k₃ - k₁`, `r`, `k₁ + r`, `k₃ + r`, `l`,
`l + k₁`, `l + k₃`. The factor of each momentum is a function for small momenta or a function for
large momenta. A product of nine such factors is integrable if its exponents are a mean of bases.

* `lineC`: the nine momenta;
* `Size`: the factor of a momentum, `Size.fac`; `Weight`: what is used of the electron weight;
* `Certificate`: weights of bases, with the common denominator `17`, and the resulting exponents;
* `integrable_sizes`: **a product with a certificate is integrable**.
-/

@[expose] public section

open MeasureTheory QED.DimReg
open QED.FourLoop.LoopB.Link (loopFac slack loopFac_nonneg measurable_loopFac loopFac_le_one
  integrable_loopFac integrable_split)

namespace QED.FourLoop.LoopC

/-- The coefficients of `k₁, k₃, l, r` in the nine momenta. -/
def lineC : Fin 9 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, 1, 0, 0], ![0, 0, 0, 1],
  ![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]]

/-- The nine momenta. -/
def momC (h : Fin 9) (k : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ := ∑ i, (lineC h i : ℝ) • k i

/-! ### The factors -/

/-- What is used of the weight `e` of an electron line. -/
structure Weight (e : (Fin 4 → ℝ) → ℝ) : Prop where
  measurable : Measurable e
  nonneg : ∀ v, 0 ≤ e v
  small : ∀ s a : ℕ, s ≤ 2 → a ≤ 3 → ∀ θ : ℝ, (s + a : ℝ) < 4 * θ → (s + 2 * a : ℝ) < 7 * θ →
    0 < θ → IntegrableOn (fun v : Fin 4 → ℝ => (‖v‖ ^ (-(s : ℝ)) * e v ^ a) ^ θ⁻¹) {v | ‖v‖ < 1}

/-- The factor of a momentum: for small momenta the power `-s` of the length and the power `a` of
the electron weight, for large momenta the power `-u`. -/
inductive Size where
  /-- Small momenta. -/
  | small (s a : ℕ)
  /-- Large momenta. -/
  | large (u : ℕ)
  deriving DecidableEq

/-- The factor as a function. -/
noncomputable def Size.fac (e : (Fin 4 → ℝ) → ℝ) : Size → (Fin 4 → ℝ) → ℝ
  | .small s a => fun v => if ‖v‖ < 1 then ‖v‖ ^ (-(s : ℝ)) * e v ^ a else 0
  | .large u => loopFac u

/-- The condition on the exponent `t / 17` of a factor. -/
def Size.ok : Size → ℕ → Bool
  | .small s a, t => (t.beq 0 && s.beq 0 && a.beq 0) ||
      (s.ble 2 && a.ble 3 && Nat.blt 0 t && ((s + a) * 17).blt (4 * t) &&
        ((s + 2 * a) * 17).blt (7 * t))
  | .large u, t => t.beq 0 || (400 * t + 17).blt (1700 * u)

variable {e : (Fin 4 → ℝ) → ℝ}

theorem Size.measurable_fac (he : Weight e) (z : Size) : Measurable (z.fac e) := by
  have := he.measurable
  cases z with
  | small s a =>
    exact Measurable.ite (measurableSet_lt measurable_norm measurable_const) (by fun_prop)
      measurable_const
  | large u => exact measurable_loopFac u

theorem Size.fac_nonneg (he : Weight e) (z : Size) (v : Fin 4 → ℝ) : 0 ≤ z.fac e v := by
  cases z with
  | small s a =>
    have := he.nonneg v
    simp only [Size.fac]
    split_ifs <;> positivity
  | large u => exact loopFac_nonneg u v

/-- A power of the factor is integrable, or the exponent is zero and the factor is at most `1`. -/
theorem Size.ok_spec (he : Weight e) {z : Size} {t : ℕ} (h : z.ok t = true) :
    (0 < t ∧ Integrable fun v => z.fac e v ^ ((t : ℝ) / 17)⁻¹) ∨
      t = 0 ∧ ∀ v, z.fac e v ≤ 1 := by
  cases z with
  | small s a =>
    simp only [Size.ok, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
      Nat.blt_eq] at h
    rcases h with ⟨⟨ht, hs⟩, ha⟩ | ⟨⟨⟨⟨hs, ha⟩, ht⟩, h1⟩, h2⟩
    · subst hs ha
      refine .inr ⟨ht, fun v => ?_⟩
      simp only [Size.fac]
      split_ifs <;> simp
    · refine .inl ⟨ht, ?_⟩
      have h1' : ((s + a) * 17 : ℝ) < 4 * t := by exact_mod_cast h1
      have h2' : ((s + 2 * a) * 17 : ℝ) < 7 * t := by exact_mod_cast h2
      have ht' : (0 : ℝ) < t := by exact_mod_cast ht
      have hm : MeasurableSet {v : Fin 4 → ℝ | ‖v‖ < 1} := measurableSet_lt measurable_norm
        measurable_const
      have hθ : ((t : ℝ) / 17)⁻¹ ≠ 0 := by positivity
      refine ((integrable_indicator_iff hm).2 (he.small s a hs ha (t / 17) (by linarith)
        (by linarith) (by positivity))).congr (.of_forall fun v => ?_)
      by_cases hv : ‖v‖ < 1
      · rw [Set.indicator_of_mem (by exact hv)]
        simp only [Size.fac, hv, ite_true]
      · rw [Set.indicator_of_notMem (by exact hv)]
        simp only [Size.fac, hv, ite_false, Real.zero_rpow hθ]
  | large u =>
    simp only [Size.ok, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    by_cases ht : t = 0
    · exact .inr ⟨ht, loopFac_le_one u⟩
    · have h1 := h.resolve_left ht
      have h1' : (400 * t + 17 : ℝ) < 1700 * u := by exact_mod_cast h1
      have ht' : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
      refine .inl ⟨Nat.pos_of_ne_zero ht, integrable_loopFac ?_ (by positivity) ?_⟩
      · rintro rfl
        push_cast at h1'
        linarith
      · rw [slack]
        linarith

/-! ### The certificates -/

/-- Weights of bases with the sum `17`. A base is the list of its four momenta. -/
abbrev Certificate := List (ℕ × (Fin 4 → Fin 9))

/-- The exponent of a momentum, times `17`. -/
def Certificate.expo (l : Certificate) (h : Fin 9) : ℕ :=
  (l.map fun p => if p.2 0 = h ∨ p.2 1 = h ∨ p.2 2 = h ∨ p.2 3 = h then p.1 else 0).sum

/-- The conditions on a certificate alone. -/
def Certificate.valid (l : Certificate) : Bool :=
  (l.map Prod.fst).sum == 17 && l.all fun p =>
    LineCone.detL 4 (List.ofFn fun i => List.ofFn (lineC (p.2 i))) != 0

theorem Certificate.isBase {l : Certificate} (hl : l.valid = true) :
    ∀ p ∈ l, LineCone.IsBase (fun h i => (lineC h i : ℝ)) p.2 := by
  intro p hp
  have h1 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hl).2 p hp
  let A : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i => lineC (p.2 i)
  have h2 : A.det ≠ 0 := fun h => by
    rw [bne_iff_ne] at h1
    exact h1 ((LineCone.detL_eq 4 A).trans h)
  have h3 : ((A.det : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 h2
  rw [Int.cast_det] at h3
  exact h3

private theorem cast_sum_div {α : Type*} (f : α → ℕ) (l : List α) :
    ((l.map f).sum : ℝ) / 17 = (l.map fun p => (f p : ℝ) / 17).sum := by
  induction l with
  | nil => simp
  | cons p l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih,
      Nat.cast_add, add_div]

private theorem sum_expo (l : Certificate) (hl : ∀ p ∈ l, Function.Injective p.2) (h : Fin 9) :
    (l.expo h : ℝ) / 17 =
      ∑ j : Fin l.length, ∑ a, if (l.get j).2 a = h then ((l.get j).1 : ℝ) / 17 else 0 := by
  have h1 (p) (hp : p ∈ l) :
      ((if p.2 0 = h ∨ p.2 1 = h ∨ p.2 2 = h ∨ p.2 3 = h then p.1 else 0 : ℕ) : ℝ) / 17 =
        ∑ a, if p.2 a = h then (p.1 : ℝ) / 17 else 0 := by
    by_cases h2 : ∃ a, p.2 a = h
    · obtain ⟨a, ha⟩ := h2
      have h3 : p.2 0 = h ∨ p.2 1 = h ∨ p.2 2 = h ∨ p.2 3 = h := by
        fin_cases a <;> simp_all
      rw [ite_eq_left h3, Finset.sum_eq_single a (fun b _ hb => ite_eq_right fun h4 =>
        hb (hl p hp (h4.trans ha.symm))) (by simp), ite_eq_left ha]
    · push Not at h2
      simp [h2]
  have h2 := Fin.sum_univ_fun_getElem l fun p => ∑ a, if p.2 a = h then (p.1 : ℝ) / 17 else 0
  refine Eq.trans ?_ h2.symm
  rw [Certificate.expo, cast_sum_div]
  exact congrArg List.sum (List.map_congr_left h1)

/-- **A product with a certificate is integrable.** -/
theorem integrable_sizes (he : Weight e) {l : Certificate} (hl : l.valid = true) {z : Fin 9 → Size}
    (hz : ∀ h, (z h).ok (l.expo h) = true) :
    Integrable fun k : Fin 4 → Fin 4 → ℝ => ∏ h, (z h).fac e (momC h k) := by
  have hb := l.isBase hl
  have hinj : ∀ p ∈ l, Function.Injective p.2 := fun p hp a a' ha => by
    by_contra hne
    exact hb p hp (Matrix.det_zero_of_row_eq hne (by funext i; simp [ha]))
  refine integrable_prod_of_bases (fun h i => (lineC h i : ℝ))
    (fun j : Fin l.length => (l.get j).2) (fun j => hb _ (l.get_mem j))
    (fun j => ((l.get j).1 : ℝ) / 17) (fun j => by positivity) ?_
    (g := fun h => (z h).fac e) (fun h => (z h).measurable_fac he) (fun h => (z h).fac_nonneg he)
    (sum_expo l hinj) ?_ ?_
  · refine (Fin.sum_univ_fun_getElem l fun p => (p.1 : ℝ) / 17).trans ?_
    rw [← cast_sum_div Prod.fst, eq_of_beq (Bool.and_eq_true_iff.1 hl).1]
    norm_num
  · intro h h1
    refine ((Size.ok_spec he (hz h)).resolve_right fun h2 => ?_).2
    rw [h2.1] at h1
    simp at h1
  · intro h h1
    refine ((Size.ok_spec he (hz h)).resolve_left fun h2 => ?_).2
    have h3 : (0 : ℝ) < l.expo h := by exact_mod_cast h2.1
    exact (div_pos h3 (by norm_num)).ne' h1

end QED.FourLoop.LoopC

end
