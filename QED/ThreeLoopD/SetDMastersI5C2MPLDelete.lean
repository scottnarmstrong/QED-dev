/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopD.SetDMastersI5C2MPL
public import QED.ThreeLoopD.SetDMastersI5C2PoleDiff
import QED.ThreeLoopD.SetDMastersI5C1Kx
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The deletion formula for parameter variation

The candidate parameter derivative of an iterated integral is a linear
combination of shorter words. We prove that its endpoint derivative is the
parameter derivative of the integrand, and that its limit at the base is zero.
-/

public section

open Set Filter Topology
open QED.Polylog.HPL

namespace QED.ThreeLoopD.I5C2Pole

/-- Deletion terms from the interior edges and the edge at the origin.
An edge contributes once for each of its incident letters, with opposite signs. -/
@[expose] noncomputable def edgeDeletions (s : ℝ) :
    List I5C2Pole → List (ℂ × List I5C2Pole)
  | [] => []
  | [a] => [(-edge s a .zero, [])]
  | a :: b :: w =>
    (edge s a b, a :: w) :: (-edge s a b, b :: w) ::
      (edgeDeletions s (b :: w)).map (fun p => (p.1, a :: p.2))

/-- Evaluate a list of linear terms in the iterated integrals. -/
@[expose] noncomputable def evalDeletions (s : ℝ) (L : List (ℂ × List I5C2Pole))
    (x : ℝ) : ℂ :=
  (L.map fun p => p.1 * iterated s p.2 x).sum

/-- The deletion formula including the contribution from the moving upper endpoint of the path
when measuring its difference from the first pole. The endpoint argument is fixed in the
parameter differentiation. -/
@[expose] noncomputable def deletionDerivative (s : ℝ) : List I5C2Pole → ℝ → ℂ
  | [], _ => 0
  | a :: w, x => boundary s a x * iterated s w x + evalDeletions s (edgeDeletions s (a :: w)) x

private theorem hasDerivAt_evalDeletions_prefix {s x : ℝ}
    (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (a : I5C2Pole)
    (L : List (ℂ × List I5C2Pole)) :
    HasDerivAt (evalDeletions s (L.map fun p => (p.1, a :: p.2)))
      (kernel s a x * evalDeletions s L x) x := by
  induction L with
  | nil =>
    change HasDerivAt (fun _ => 0) (kernel s a x * 0) x
    rw [mul_zero]
    exact hasDerivAt_const x 0
  | cons p L ih =>
    unfold evalDeletions at *
    simp only [List.map_cons, List.sum_cons]
    exact (((hasDerivAt_iterated_cons hs hx a p.2).const_mul p.1).add ih).congr_deriv
      (by ring)

/-- Differentiating the deletion formula at the upper endpoint gives the
product-rule expression for the change of the integral's density. -/
theorem hasDerivAt_deletionDerivative_cons {s x : ℝ} (hs : s ∈ Ioo 0 1)
    (hx : x ∈ Ioo 0 1) (a : I5C2Pole) (w : List I5C2Pole) :
    HasDerivAt (deletionDerivative s (a :: w))
      (speed s a * kernel s a x ^ 2 * iterated s w x +
        kernel s a x * deletionDerivative s w x) x := by
  cases w with
  | nil =>
    have he : deletionDerivative s [a] = fun y => boundary s a y + (-edge s a .zero) := by
      funext y
      simp only [deletionDerivative, edgeDeletions, evalDeletions, iterated_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, mul_one, add_zero]
    rw [he]
    change HasDerivAt _ (_ * 1 + _ * 0) x
    rw [mul_one, mul_zero, add_zero]
    exact (hasDerivAt_boundary_arg hs hx a).add_const (-edge s a .zero)
  | cons b w =>
    have h1 := (hasDerivAt_boundary_arg hs hx a).mul (hasDerivAt_iterated_cons hs hx b w)
    have h2 := (hasDerivAt_iterated_cons hs hx a w).const_mul (edge s a b)
    have h3 := (hasDerivAt_iterated_cons hs hx b w).const_mul (-edge s a b)
    have h4 := hasDerivAt_evalDeletions_prefix hs hx a (edgeDeletions s (b :: w))
    have hd := h1.add (h2.add (h3.add h4))
    change HasDerivAt
      (fun y => boundary s a y * iterated s (b :: w) y +
        (edge s a b * iterated s (a :: w) y +
          (-edge s a b * iterated s (b :: w) y +
            evalDeletions s ((edgeDeletions s (b :: w)).map fun p => (p.1, a :: p.2)) y))) _ x
    refine hd.congr_deriv ?_
    change speed s a * kernel s a x ^ 2 * iterated s (b :: w) x +
      boundary s a x * (kernel s b x * iterated s w x) +
        (edge s a b * (kernel s a x * iterated s w x) +
          (-edge s a b * (kernel s b x * iterated s w x) +
            kernel s a x * evalDeletions s (edgeDeletions s (b :: w)) x)) = _
    rw [deletionDerivative]
    linear_combination iterated s w x * boundary_kernel_edge hs hx a b

private theorem length_of_mem_edgeDeletions {s : ℝ} {a : I5C2Pole} {w : List I5C2Pole}
    {p : ℂ × List I5C2Pole} (hp : p ∈ edgeDeletions s (a :: w)) : p.2.length = w.length := by
  induction w generalizing a p with
  | nil =>
    simp only [edgeDeletions, List.mem_singleton] at hp
    subst p
    rfl
  | cons b w ih =>
    simp only [edgeDeletions, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
    · rfl
    · rfl
    · simp only [List.length_cons, ih hq]

private noncomputable def zeroCoeff (L : List (ℂ × List I5C2Pole)) : ℂ :=
  (L.map fun p => if AllZero (p.2.map shadow) then p.1 else 0).sum

private theorem zeroCoeff_prefix (a : I5C2Pole) (L : List (ℂ × List I5C2Pole)) :
    zeroCoeff (L.map fun p => (p.1, a :: p.2)) = if a = .zero then zeroCoeff L else 0 := by
  by_cases ha : a = .zero
  · subst a
    simp [zeroCoeff, List.map_map, Function.comp_def, shadow]
  · simp [zeroCoeff, List.map_map, Function.comp_def, shadow_eq_zero_iff, ha]

private theorem zeroCoeff_edgeDeletions (s : ℝ) (a : I5C2Pole) (w : List I5C2Pole) :
    zeroCoeff (edgeDeletions s (a :: w)) =
      if AllZero (w.map shadow) then -edge s a .zero else 0 := by
  induction w generalizing a with
  | nil =>
    simp [zeroCoeff, edgeDeletions]
  | cons b w ih =>
    simp only [edgeDeletions, zeroCoeff, List.map_cons, List.sum_cons, List.map_cons,
      allZero_cons, shadow_eq_zero_iff]
    change (if a = .zero ∧ AllZero (w.map shadow) then edge s a b else 0) +
      ((if b = .zero ∧ AllZero (w.map shadow) then -edge s a b else 0) +
        zeroCoeff ((edgeDeletions s (b :: w)).map fun p => (p.1, a :: p.2))) = _
    rw [zeroCoeff_prefix, ih]
    by_cases hw : AllZero (w.map shadow)
    · by_cases ha : a = .zero
      · subst a
        by_cases hb : b = .zero
        · subst b
          simp [hw, edge]
        · simp [hw, hb, edge_symm s .zero b]
      · by_cases hb : b = .zero
        · subst b
          simp [ha, hw]
        · simp [ha, hb, hw]
    · simp [hw]

private noncomputable def evalNonzeroDeletions (s : ℝ) (L : List (ℂ × List I5C2Pole))
    (x : ℝ) : ℂ :=
  (L.map fun p => if AllZero (p.2.map shadow) then 0 else
    p.1 * iterated s p.2 x).sum

private noncomputable def logWord (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.log x ^ n / (n.factorial : ℝ) : ℝ) : ℂ)

private theorem evalDeletions_eq (s x : ℝ) (n : ℕ) :
    ∀ (L : List (ℂ × List I5C2Pole)), (∀ p ∈ L, p.2.length = n) →
      evalDeletions s L x = zeroCoeff L * logWord n x + evalNonzeroDeletions s L x
  | [], _ => by simp [evalDeletions, zeroCoeff, evalNonzeroDeletions]
  | p :: L, h => by
    have hn := h p (List.mem_cons_self ..)
    have hL : ∀ q ∈ L, q.2.length = n := fun q hq => h q (List.mem_cons_of_mem _ hq)
    change p.1 * iterated s p.2 x + evalDeletions s L x = _
    rw [evalDeletions_eq s x n L hL]
    simp only [zeroCoeff, evalNonzeroDeletions, List.map_cons, List.sum_cons]
    by_cases hp : AllZero (p.2.map shadow)
    · simp only [hp, ↓reduceIte, iterated_of_allZero hp, hpl_of_allZero hp, List.length_map, hn]
      rw [← logWord]
      ring
    · simp only [hp, ↓reduceIte, zero_add]
      ring

private theorem tendsto_evalNonzeroDeletions {s : ℝ} (hs : s ∈ Ioo 0 1)
    (L : List (ℂ × List I5C2Pole)) :
    Tendsto (evalNonzeroDeletions s L) (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_list_sum (l := L)
    (f := fun p x => if AllZero (p.2.map shadow) then 0 else p.1 * iterated s p.2 x)
    (a := fun _ => (0 : ℂ)) (x := 𝓝[>] 0) fun p _ => by
      by_cases hp : AllZero (p.2.map shadow)
      · simpa only [hp, ↓reduceIte] using tendsto_const_nhds
      · simpa only [hp, ↓reduceIte, mul_zero] using
          (tendsto_iterated_zero hs hp).const_mul p.1
  change Tendsto (fun x => (L.map fun p =>
    if AllZero (p.2.map shadow) then 0 else p.1 * iterated s p.2 x).sum) (𝓝[>] 0) (𝓝 0)
  simpa using ht

private theorem tendsto_boundary {s : ℝ} (hs : s ∈ Ioo 0 1) (a : I5C2Pole) :
    Tendsto (boundary s a) (𝓝[>] 0) (𝓝 (edge s a .zero)) := by
  rw [← boundary_at_zero]
  exact (continuousAt_boundary_zero hs a).tendsto.mono_left nhdsWithin_le_nhds

private theorem boundary_sub_edge {s x : ℝ} (hs : s ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1)
    {a : I5C2Pole} (ha : a ≠ .zero) :
    boundary s a x - edge s a .zero = -kernel s a x * edge s a .zero * (x : ℂ) := by
  rw [← boundary_at_zero]
  have h0 := position_ne_zero hs ha
  have hx' := sub_position_ne_zero hs hx a
  unfold boundary kernel
  rw [Complex.ofReal_zero, zero_sub, inv_neg]
  field_simp
  ring

private theorem tendsto_boundary_sub_edge_mul_logWord {s : ℝ} (hs : s ∈ Ioo 0 1)
    (a : I5C2Pole) (n : ℕ) :
    Tendsto (fun x => (boundary s a x - edge s a .zero) * logWord n x) (𝓝[>] 0) (𝓝 0) := by
  by_cases ha : a = .zero
  · subst a
    simp only [boundary_zero_pole, edge, sub_self, zero_div, zero_mul]
    exact tendsto_const_nhds
  have hc : ContinuousAt (kernel s a) 0 :=
    (Complex.continuous_ofReal.continuousAt.sub continuousAt_const).inv₀
      (by simpa using position_ne_zero hs ha)
  have hk' : Tendsto (kernel s a) (𝓝[>] 0) (𝓝 (kernel s a 0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hk := hk'.neg.mul_const (edge s a .zero)
  have hl : Tendsto (fun x : ℝ => (x : ℂ) * logWord n x) (𝓝[>] 0) (𝓝 0) := by
    have h := (i5C1_tendsto_log_pow_mul_self n).div_const (n.factorial : ℝ)
    have hr : Tendsto (fun x : ℝ => x * (Real.log x ^ n / (n.factorial : ℝ)))
        (𝓝[>] 0) (𝓝 0) := by simpa [mul_comm, mul_div_assoc] using h
    simpa only [logWord, Complex.ofReal_mul, Complex.ofReal_zero] using
      (Filter.tendsto_ofReal_iff.2 hr)
  apply (show Tendsto
    (fun x => -kernel s a x * edge s a .zero * ((x : ℂ) * logWord n x))
      (𝓝[>] 0) (𝓝 0) by simpa using hk.mul hl).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [boundary_sub_edge hs hx ha]
  ring

/-- The deletion expression has no constant or logarithmic term at the base.
Deleting the only nonzero letter leaves a pure-zero word with cancelling coefficients. -/
theorem tendsto_deletionDerivative_zero {s : ℝ} (hs : s ∈ Ioo 0 1)
    (w : List I5C2Pole) :
    Tendsto (deletionDerivative s w) (𝓝[>] 0) (𝓝 0) := by
  cases w with
  | nil => exact tendsto_const_nhds
  | cons a w =>
    have h := tendsto_evalNonzeroDeletions hs (edgeDeletions s (a :: w))
    have he (x : ℝ) := evalDeletions_eq s x w.length (edgeDeletions s (a :: w))
      (fun _ hp => length_of_mem_edgeDeletions hp)
    by_cases hw : AllZero (w.map shadow)
    · have ht := (tendsto_boundary_sub_edge_mul_logWord hs a w.length).add h
      rw [zero_add] at ht
      apply ht.congr'
      filter_upwards [] with x
      rw [deletionDerivative, he, zeroCoeff_edgeDeletions, ite_eq_left hw,
        iterated_of_allZero hw, hpl_of_allZero hw, List.length_map, ← logWord]
      ring
    · have ht := ((tendsto_boundary hs a).mul (tendsto_iterated_zero hs hw)).add h
      rw [mul_zero, zero_add] at ht
      apply ht.congr'
      filter_upwards [] with x
      rw [deletionDerivative, he, zeroCoeff_edgeDeletions, ite_eq_right hw, zero_mul, zero_add]

end QED.ThreeLoopD.I5C2Pole
