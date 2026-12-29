/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LineTrace.Check
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# The traces for every value of the dimension

In `trace_eq` the dimension is a unit, like the labels. Both sides are polynomials in the dimension,
so the identity holds for every element of the ring, also for zero.

* `dataAt`: the data for any dimension, where the labels are units;
* `trace_eq_at`: **the sum of the traces of the words of a program for any dimension**.
-/

@[expose] public section

open Polynomial LaurentPolynomial

namespace QED.FourLoop.LineTrace

open QED.FourLoop.LineTrace.Kernel

noncomputable section

variable {R : Type*} [CommRing R]

/-- The data for the dimension `δ`; the labels are units, the unit number `0` is not used. -/
def dataAt (δ : R) (u : ℕ → Rˣ) (G : Gram) : Data R :=
  ⟨δ, fun i j => linOf u (G i j), fun j => ((u (j + 1))⁻¹ : Rˣ)⟩

/-- A ring map sends the value of a monomial to the value at the images, if it does so for all
variables of the monomial. -/
theorem map_mono {S : Type*} [CommRing S] (φ : R →+* S) (u : ℕ → Rˣ) (v : ℕ → Sˣ) {m : Exps}
    (h : ∀ i, m i ≠ 0 → φ (u i) = v i) : φ (mono u m) = mono v m := by
  classical
  induction m using Finsupp.induction with
  | zero => rw [mono_zero, mono_zero, Units.val_one, Units.val_one, map_one]
  | single_add i e m hi he ih =>
    have h0 : m i = 0 := Finsupp.notMem_support_iff.1 hi
    have h1 : Units.map (φ : R →* S) (u i) = v i := Units.ext (h i (by
      rw [Finsupp.add_apply, h0, Finsupp.single_eq_same, add_zero]; exact he))
    rw [mono_add, mono_add, Units.val_mul, Units.val_mul, map_mul, ih fun j hj => h j (by
      rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with hij
      · subst hij; exact absurd h0 hj
      · rwa [zero_add]), mono_single, mono_single, ← h1, ← map_zpow]
    rfl

/-- A ring map sends the value of a linear form to its value at the images of the labels. -/
theorem map_linOf {S : Type*} [CommRing S] (φ : R →+* S) (u : ℕ → Rˣ) (v : ℕ → Sˣ)
    (h : ∀ i, i ≠ 0 → φ (u i) = v i) (l : List (ℕ × ℤ)) : φ (linOf u l) = linOf v l := by
  rw [linOf, linOf, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, map_mul, map_intCast]
  split_ifs with h0
  · rw [map_one]
  · rw [h _ h0]

/-- A ring map sends the data for the dimension `δ` to the data for the image of `δ` at the images
of the labels. -/
theorem dataAt_map {S : Type*} [CommRing S] (φ : R →+* S) (u : ℕ → Rˣ) (v : ℕ → Sˣ)
    (h : ∀ i, i ≠ 0 → φ (u i) = v i) (δ : R) (G : Gram) :
    (dataAt δ u G).map φ = dataAt (φ δ) v G := by
  rw [Data.map, dataAt, dataAt]
  congr 1
  · funext i j
    exact map_linOf φ u v h _
  · funext j
    have h1 : Units.map (φ : R →* S) (u (j + 1)) = v (j + 1) :=
      Units.ext (h _ (Nat.succ_ne_zero j))
    rw [← h1, ← map_inv]
    rfl

/-- The polynomial with the coefficients `T` for the dimension `δ`. -/
def Lay.valueAt (L : Lay) (T : Target) (δ : R) (u : ℕ → Rˣ) : R := (T.map fun g => (g.2.map fun e =>
  ((mono u (L.expT g.1 e.1) : Rˣ) : R) * polyAt e.2 δ).sum).sum

/-- A ring map commutes with the value of a list of coefficients for a dimension. -/
theorem Lay.map_valueAt {S : Type*} [CommRing S] (φ : R →+* S) (u : ℕ → Rˣ) (v : ℕ → Sˣ)
    (h : ∀ i, i ≠ 0 → φ (u i) = v i) {L : Lay} (h0 : 0 ∉ L.labels) (T : Target) (δ : R) :
    φ (L.valueAt T δ u) = L.valueAt T (φ δ) v := by
  rw [valueAt, valueAt, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun g _ => ?_)
  rw [Function.comp_apply, map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, map_mul, map_polyAt, map_mono φ u v fun i hi => h i fun e => hi ?_]
  subst e
  rw [Lay.labels, List.mem_append, not_or] at h0
  rw [Lay.expT, Finsupp.add_apply, expo_zero h0.1, expo_zero (by
    rw [List.map_map]; exact h0.2), add_zero]

/-- **The traces of the words of a program for any dimension.** -/
theorem trace_eq_at {L : Lay} {Z μ : ℕ} {G : Gram} (h5 : ∀ i j, 5 ≤ i ∨ 5 ≤ j → G i j = [])
    {l : List Ins} {ws : List Term} {S : List (List (ℕ × ℤ))} {T : Target} {basis : ℕ → V}
    {q : Prog} {e : ℕ} (hw : words l = some ws) (hs : Side L Z G ws S μ T)
    (hb : ∀ i < 5, basis i = .mk (compOf [(i, 1)]) ((L.tab Z G).dots [(i, 1)]))
    (hq : (L.tab Z G).compile l [⟨[], L.k0⟩] = some q) (hr : L.run basis q e T = true)
    (δ : R) (u : ℕ → Rˣ) :
    (ws.map (Term.trace (dataAt δ u G))).sum = 4 * L.valueAt T δ u := by
  have h0 : 0 ∉ L.labels := (List.nodup_cons.1 hs.good.nodup).1
  -- the dimension is a variable
  let c (i : ℕ) : R[X]ˣ := Units.map (C : R →+* R[X]) (u i)
  let v (i : ℕ) : R[T;T⁻¹]ˣ := if i = 0 then (isUnit_T 1).unit
    else Units.map (Polynomial.toLaurent : R[X] →+* R[T;T⁻¹]) (c i)
  have hv (i : ℕ) (hi : i ≠ 0) : (Polynomial.toLaurent : R[X] →+* R[T;T⁻¹]) (c i) = v i := by
    simp only [v, ite_eq_right hi]
    rfl
  have hv0 : (v 0 : R[T;T⁻¹]) = Polynomial.toLaurent (Polynomial.X : R[X]) := by
    simp [v]
  have key : (ws.map (Term.trace (dataAt Polynomial.X c G))).sum =
      4 * L.valueAt T Polynomial.X c := by
    refine Polynomial.toLaurent_injective ?_
    have h1 := trace_eq h5 hw hs hb hq hr v
    have h2 : dataOf v G = dataAt (v 0 : R[T;T⁻¹]) v G := rfl
    have h3 (t : Term) : (Polynomial.toLaurent : R[X] →+* R[T;T⁻¹])
        (t.trace (dataAt Polynomial.X c G)) = t.trace (dataOf v G) := by
      rw [map_trace, dataAt_map _ c v hv, h2, hv0]
    have h4 := L.map_valueAt (Polynomial.toLaurent : R[X] →+* R[T;T⁻¹]) c v hv h0 T Polynomial.X
    rw [map_mul, map_ofNat, h4, map_list_sum, List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun t _ => h3 t)) (h1.trans ?_)
    rw [← hv0]
    rfl
  have hc (i : ℕ) (_ : i ≠ 0) : Polynomial.evalRingHom δ (c i) = u i := by simp [c]
  have h1 := congrArg (Polynomial.evalRingHom δ) key
  rw [map_mul, map_ofNat, L.map_valueAt _ c u hc h0, map_list_sum, List.map_map] at h1
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at h1
  rw [← h1]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, ← Polynomial.coe_evalRingHom, map_trace, dataAt_map _ c u hc,
    Polynomial.coe_evalRingHom, Polynomial.eval_X]

end

end QED.FourLoop.LineTrace

end
