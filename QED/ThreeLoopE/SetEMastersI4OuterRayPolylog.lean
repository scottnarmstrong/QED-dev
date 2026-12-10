/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterRayFactor
public import QED.ThreeLoopE.SetEMastersI4OuterRaySum
public import QED.ThreeLoopE.SetEMastersI4P1OuterFiniteTrilog
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Set (e), master I₄: rational polylogarithms as ray words

The differential of a dilogarithm or trilogarithm prepends the letters
of the argument's logarithmic derivative. The constant coefficient of
the expansion at zero determines the integration constant.
-/

@[expose] public section

open Set Real Filter Topology Polynomial
open QED.Polylog.HPL

namespace QED.ThreeLoopE

/-- Multiply every coefficient in a ray sum by a scalar. -/
noncomputable def I4RaySum.scale (c : ℝ) (s : I4RaySum) : I4RaySum :=
  s.map fun (d, w) => (c * d, w)

theorem i4_ray_sum_value_scale (c : ℝ) (s : I4RaySum) (x : ℝ) :
    (I4RaySum.scale c s).value x = c * s.value x := by
  induction s with
  | nil => simp [I4RaySum.scale]
  | cons p s ih =>
    obtain ⟨d, w⟩ := p
    change c * d * i4RayWord w x + (I4RaySum.scale c s).value x =
      c * (d * i4RayWord w x + I4RaySum.value s x)
    rw [ih]
    ring

private theorem i4_ray_sum_scale_deriv (c : ℝ) (s : I4RaySum) {d x : ℝ}
    (h : HasDerivAt s.value d x) : HasDerivAt (I4RaySum.scale c s).value (c * d) x :=
  (h.const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall fun t => i4_ray_sum_value_scale c s t)

private theorem i4_ray_sum_append_deriv (s t : I4RaySum) {d e x : ℝ}
    (hs : HasDerivAt s.value d x) (ht : HasDerivAt t.value e x) :
    HasDerivAt (I4RaySum.value (s ++ t)) (d + e) x :=
  (hs.add ht).congr_of_eventuallyEq (Eventually.of_forall fun u => i4_ray_sum_value_append s t u)

private theorem i4_ray_sum_scale_const (c : ℝ) (s : I4RaySum) :
    ((I4RaySum.scale c s).expansion).coeff 0 = c * s.expansion.coeff 0 := by
  induction s with
  | nil => simp [I4RaySum.scale, I4RaySum.expansion]
  | cons p s ih =>
    obtain ⟨d, w⟩ := p
    change (I4RaySum.expansion ((c * d, w) :: I4RaySum.scale c s)).coeff 0 =
      c * (I4RaySum.expansion ((d, w) :: s)).coeff 0
    rw [i4_ray_sum_const_cons, i4_ray_sum_const_cons, ih]
    split <;> ring

/-- The logarithm of a rational monomial as a ray sum. -/
noncomputable def I4RayMonomial.logWords (m : I4RayMonomial) : I4RaySum :=
  [(log m.coefficient, []), (m.order, [.harmonic .zero]), (-m.oneOrder, [.harmonic .one]),
    (m.negOneOrder, [.harmonic .negOne]), (m.quadraticOrder, [.quadratic])]

theorem i4_ray_monomial_log_words (m : I4RayMonomial) (hc : m.coefficient ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo 0 1) : log (m.value x) = m.logWords.value x := by
  rw [i4_ray_monomial_log m hc hx]
  simp only [I4RayMonomial.logWords, i4_ray_sum_value_cons, i4_ray_sum_value_nil,
    i4_ray_word_single _ hx, show i4RayWord [] x = 1 from rfl, I4RayLetter.factor,
    I4RayLetter.sign]
  ring

/-- Integrate a ray sum against the logarithmic derivative of a monomial. -/
noncomputable def I4RayMonomial.prefix (m : I4RayMonomial) (s : I4RaySum) : I4RaySum :=
  I4RaySum.scale m.order (I4RaySum.prefix (.harmonic .zero) s) ++
    I4RaySum.scale (-m.oneOrder) (I4RaySum.prefix (.harmonic .one) s) ++
    I4RaySum.scale m.negOneOrder (I4RaySum.prefix (.harmonic .negOne) s) ++
    I4RaySum.scale m.quadraticOrder (I4RaySum.prefix .quadratic s)

theorem i4_ray_monomial_prefix_deriv (m : I4RayMonomial) (s : I4RaySum) {x : ℝ}
    (hx : x ∈ Ioo 0 1) : HasDerivAt (m.prefix s).value (m.logDeriv x * s.value x) x := by
  have h0 := i4_ray_sum_scale_deriv (m.order : ℝ) _ (i4_ray_sum_prefix_deriv s (.harmonic .zero) hx)
  have h1 := i4_ray_sum_scale_deriv (-(m.oneOrder : ℝ)) _
    (i4_ray_sum_prefix_deriv s (.harmonic .one) hx)
  have hN := i4_ray_sum_scale_deriv (m.negOneOrder : ℝ) _
    (i4_ray_sum_prefix_deriv s (.harmonic .negOne) hx)
  have hQ := i4_ray_sum_scale_deriv (m.quadraticOrder : ℝ) _
    (i4_ray_sum_prefix_deriv s .quadratic hx)
  refine (i4_ray_sum_append_deriv _ _ (i4_ray_sum_append_deriv _ _
    (i4_ray_sum_append_deriv _ _ h0 h1) hN) hQ).congr_deriv ?_
  dsimp only [I4RayMonomial.logDeriv, I4RayLetter.kernel]
  ring

theorem i4_ray_monomial_prefix_const (m : I4RayMonomial) (s : I4RaySum) :
    (m.prefix s).expansion.coeff 0 = 0 := by
  simp only [I4RayMonomial.prefix, i4_ray_sum_expansion_append, coeff_add, i4_ray_sum_scale_const,
    i4_ray_sum_prefix_const, mul_zero, add_zero]

/-- A dilogarithm word sum from its argument, complement and finite part. -/
noncomputable def I4RayMonomial.dilogWords (m q : I4RayMonomial) (c : ℝ) : I4RaySum :=
  (c, []) :: I4RaySum.scale (-1) (m.prefix q.logWords)

/-- A trilogarithm word sum from its argument, complement and the two finite parts. -/
noncomputable def I4RayMonomial.trilogWords (m q : I4RayMonomial) (c₂ c₃ : ℝ) : I4RaySum :=
  (c₃, []) :: m.prefix (m.dilogWords q c₂)

private theorem i4_ray_sum_const_deriv (s : I4RaySum) {c d x : ℝ}
    (h : HasDerivAt s.value d x) :
    HasDerivAt (I4RaySum.value ((c, []) :: s)) d x := by
  refine (h.const_add c).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  rw [i4_ray_sum_value_cons, show i4RayWord [] t = 1 from rfl, mul_one]

theorem i4_ray_monomial_dilog_words (m q : I4RayMonomial)
    (hm : m.coefficient ≠ 0) (hq : q.coefficient ≠ 0)
    (hcomp : ∀ x ∈ Ioo 0 1, 1 - m.value x = q.value x) {P : Polynomial ℝ}
    (h0 : I4OuterLogExpansion (𝓝[>] 0) (fun x => i4RealDilog (m.value x)) P) :
    EqOn (fun x => i4RealDilog (m.value x)) (m.dilogWords q (P.coeff 0)).value (Ioo 0 1) := by
  let D := fun x => -1 * (m.logDeriv x * q.logWords.value x)
  refine i4_outer_eq_of_deriv_of_constant_coeff (d := D) ?_ ?_ h0 (i4_ray_sum_expansion _) ?_
  · intro x hx
    have hm0 := i4_ray_monomial_nonzero m hm hx
    have hq0 := i4_ray_monomial_nonzero q hq hx
    have hm1 : m.value x ≠ 1 := fun h => hq0 (by rw [← hcomp x hx, h, sub_self])
    refine ((i4_hasDerivAt_real_dilog hm1 hm0).comp x
      (i4_ray_monomial_hasDerivAt m hx)).congr_deriv ?_
    dsimp only [D]
    rw [← i4_ray_monomial_log_words q hq hx, ← hcomp x hx]
    field_simp [hm0]
  · intro x hx
    exact i4_ray_sum_const_deriv _ (i4_ray_sum_scale_deriv (-1) _
      (i4_ray_monomial_prefix_deriv m q.logWords hx))
  · simp only [I4RayMonomial.dilogWords, i4_ray_sum_const_cons, ite_true,
      i4_ray_sum_scale_const, i4_ray_monomial_prefix_const, mul_zero, add_zero]

theorem i4_ray_monomial_trilog_words (m q : I4RayMonomial)
    (hm : m.coefficient ≠ 0) (hq : q.coefficient ≠ 0)
    (hcomp : ∀ x ∈ Ioo 0 1, 1 - m.value x = q.value x)
    (hlt : ∀ x ∈ Ioo 0 1, m.value x < 1) {P Q : Polynomial ℝ}
    (h₂ : I4OuterLogExpansion (𝓝[>] 0) (fun x => i4RealDilog (m.value x)) P)
    (h₃ : I4OuterLogExpansion (𝓝[>] 0) (fun x => i4Trilog (m.value x)) Q) :
    EqOn (fun x => i4Trilog (m.value x))
      (m.trilogWords q (P.coeff 0) (Q.coeff 0)).value (Ioo 0 1) := by
  let D := fun x => m.logDeriv x * (m.dilogWords q (P.coeff 0)).value x
  refine i4_outer_eq_of_deriv_of_constant_coeff (d := D) ?_ ?_ h₃ (i4_ray_sum_expansion _) ?_
  · intro x hx
    have hm0 := i4_ray_monomial_nonzero m hm hx
    refine ((i4_hasDerivAt_trilog_of_ne (hlt x hx) hm0).comp x
      (i4_ray_monomial_hasDerivAt m hx)).congr_deriv ?_
    dsimp only [D]
    have he := i4_ray_monomial_dilog_words m q hm hq hcomp h₂ hx
    change i4RealDilog (m.value x) = _ at he
    rw [i4RealDilog, ite_eq_left (hlt x hx)] at he
    rw [← he]
    field_simp [hm0]
  · intro x hx
    exact i4_ray_sum_const_deriv _ (i4_ray_monomial_prefix_deriv m _ hx)
  · simp only [I4RayMonomial.trilogWords, i4_ray_sum_const_cons, ite_true,
      i4_ray_monomial_prefix_const, add_zero]

end QED.ThreeLoopE

end
