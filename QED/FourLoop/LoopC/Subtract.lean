/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopC.Counter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group IV(c): the subtraction does not change the values

* `value_counter`: the subtracted terms have the values of the line without inner photon, of a
  slashed photon momentum and of a mass insertion, times a tadpole;
* `subAt_eq_bareU`: **the combination of values for the products is the one for the eight diagrams
  and the two counterterms.**
-/

@[expose] public section

open Set QED.DimReg QED.DimReg.FormalTrace QED.DimReg.Frac
open QED.FourLoop.SetThree.Num (Dims irr_of_dims)

namespace QED.FourLoop.LoopC

/-- The letters in the place of the outer indices do not contain the inner photon. -/
structure PlainOuter (σ : ℕ → Letter Mom) (y z : Letter Mom) : Prop extends Outer σ y z where
  zero : Has Plain [σ 0]
  one : Has Plain [σ 1]
  two : Has Plain [σ 2]
  left : Has Plain [y]
  right : Has Plain [z]

section Counter

variable {M d : ℝ} (hM : 0 < M) (hd : d ∈ Dims) {x : Fld 4} (hx : x ∈ Outside M)
  {σ : ℕ → Letter Mom} {y z : Letter Mom}

/-- The trace of a term over its lines, for the lines of the union. -/
noncomputable abbrev term (M d : ℝ) (σ : ℕ → Letter Mom) (y z : Letter Mom) (τ : Term) : Fld 4 :=
  termVal (algebraMap ℝ (Fld 4) d) dotV (ell M) σ y z τ

theorem term_eq (M d : ℝ) (σ : ℕ → Letter Mom) (y z : Letter Mom) (τ : Term) :
    term M d σ y z τ = τ.coef * tr d (τ.word.map (Factor.sub σ) ++ tail y z) *
      (τ.den.map fun i => (ell M i)⁻¹).prod := rfl

theorem plain_tail (h : PlainOuter σ y z) : HasF Plain (tail y z) :=
  .prop (plain (by decide)) (.site h.left (.site h.right (.prop (plain (by decide)) .nil)))

include hM hd in
/-- The tadpole of power `1` by the one of power `3`. -/
theorem value_cube {X : Fld 4} (hX : X ∈ Outside M) : val M d (X * (ell M 12)⁻¹) =
    8 / ((d - 2) * (d - 4)) * val M d (X * (ell M 12)⁻¹ ^ 3) := by
  have i1 := value_square hM hd hX
  have i2 := value_simple hM hd hX
  have h2 : (d - 2 : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hd.1] : d - 2 ≠ 0)
  have h4 : (d - 4 : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hd.1] : d - 4 ≠ 0)
  push_cast at i1 i2
  generalize val M d (X * (ell M 12)⁻¹) = v₁ at *
  generalize val M d (X * (ell M 12)⁻¹ ^ 2) = v₂ at *
  generalize val M d (X * (ell M 12)⁻¹ ^ 3) = v₃ at *
  field_simp
  linear_combination (d - 4 : ℂ) * i2 - 2 * i1

include hM hd in
theorem value_last {X : Fld 4} (hX : X ∈ Outside M) :
    val M d (X * ((ell M 3)⁻¹ * ((ell M 6)⁻¹ * (ell M 6)⁻¹))) =
      (d - 2) / 4 * val M d (X * (ell M 12)⁻¹) := by
  have hs := shell_union hM
  have hd' := irr_of_dims hd
  have hN : NoLoop 3 X := fun b => shift_free b hX
  have h0 : Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) ≠ (0 : Fld 4) := by
    rw [show (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) : Fld 4) = ell M 3 from ell_three.symm]
    exact ell_ne hM 3
  have hi0 : (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) : Fld 4)⁻¹ ∈
      reg lineU (massU M) univ := by
    rw [show (Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) : Fld 4) = ell M 3 from ell_three.symm]
    exact ell_mem hM 3
  have hD : ell M 6 = Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) +
      2 * Frac.dot (Fin.castSucc 3) (Fin.last 4) := ell_six
  have i1 := value_shell_three hs hd' hN (free_le hs.on hX) hD (ell_ne hM 6) (ell_mem hM 6) h0 hi0
    (by linarith [hd.1])
  have i2 := value_shell_two hs hd' hN (free_le hs.on hX) hD (ell_ne hM 6) (ell_mem hM 6)
  rw [show ell M 3 = Frac.dot (Fin.castSucc 3) (Fin.castSucc 3) from ell_three,
    ← value_shift_rest hM hd hX]
  linear_combination i1 / 2 - i2 / 4

include hM hd hx

/-- **The values of the subtracted terms.** -/
theorem value_counter (h : PlainOuter σ y z) :
    val M d (x * ((counterTerms rU).map (term M d σ y z)).sum) =
      treeCoef d * val M d (x * term M d σ y z (treeTerm [12, 12, 12])) +
        slashCoef d * val M d (x * ((insTerms [12, 12, 12]).map (term M d σ y z)).sum) -
          shellCoef d * (val M d (x * term M d σ y z (treeTerm [6])) -
            val M d (x * ((massTerms [6]).map (term M d σ y z)).sum)) := by
  have hO := h.toOuter
  have p1 : Plain (ext + k₁) := plain (by decide)
  have p3 : Plain (ext + k₃) := plain (by decide)
  have h4 : (ell M 4)⁻¹ ∈ Outside M := ell_outside (i := 4) (by decide)
  have h5 : (ell M 5)⁻¹ ∈ Outside M := ell_outside (i := 5) (by decide)
  have n4 := ell_ne hM 4
  have n5 := ell_ne hM 5
  have ht := plain_tail h
  -- the pieces of the line
  have c3 : HasF Plain (.prop (ext + k₃) :: .site (σ 2) :: tail y z) := .prop p3 (.site h.two ht)
  have c1 : HasF Plain (.prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) :: .site (σ 2) ::
    tail y z) := .prop p1 (.site h.one c3)
  have a1 : HasF Plain [.site (σ 0), .prop (ext + k₁)] := .site h.zero (.prop p1 .nil)
  have a3 : HasF Plain [.site (σ 0), .prop (ext + k₁), .site (σ 1), .prop (ext + k₃)] :=
    .site h.zero (.prop p1 (.site h.one (.prop p3 .nil)))
  have s1 : Has Plain [Letter.vec k₁] := fun v hv => by
    rw [List.mem_singleton, Letter.vec.injEq] at hv; subst hv; exact plain (by decide)
  have s3 : Has Plain [Letter.vec k₃] := fun v hv => by
    rw [List.mem_singleton, Letter.vec.injEq] at hv; subst hv; exact plain (by decide)
  -- the factors without inner photon
  obtain ⟨P, hPd⟩ : ∃ P : Fld 4, P = x * ((ell M 4)⁻¹ * (ell M 5)⁻¹) := ⟨_, rfl⟩
  have hP : P ∈ Outside M := hPd ▸ Subalgebra.mul_mem _ hx (Subalgebra.mul_mem _ h4 h5)
  have hP4 : P * (ell M 4)⁻¹ ∈ Outside M := Subalgebra.mul_mem _ hP h4
  have hP5 : P * (ell M 5)⁻¹ ∈ Outside M := Subalgebra.mul_mem _ hP h5
  -- the inner photon at its seven places
  have v0 := value_vertex hM hd hP (a := []) .nil c1 h.zero (hO.pairs fun q => .inl (by
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)) (by
    have := hO.free
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)
  have v1 := value_vertex hM hd hP a1 c3 h.one (hO.pairs fun q => .inl (by
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)) (by
    have := hO.free
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)
  have v2 := value_vertex hM hd hP a3 ht h.two (hO.pairs fun q => .inl (by
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)) (by
    have := hO.free
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)
  have w1 := value_vertex hM hd hP4 a1 c1 s1 (hO.pairs fun q => .inl (by
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)) (by
    have := hO.free
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)
  have w3 := value_vertex hM hd hP5 a3 c3 s3 (hO.pairs fun q => .inl (by
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)) (by
    have := hO.free
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)
  have u1 := value_self hM hd hP4 a1 c1 (hO.pairs fun q => .inl (by
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)) (by
    have := hO.free
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)
  have u3 := value_self hM hd hP5 a3 c3 (hO.pairs fun q => .inl (by
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)) (by
    have := hO.free
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega)
  -- the external momentum on an inner line
  have he {k : Mom} {a c : List (Factor Mom)} (hp : PairedF (a ++ .prop (ext + k) :: c)) :
      tr d (a ++ .prop (ext + k) :: .site (.vec ext) :: .prop (ext + k) :: c) =
        lineD dotV (ext + k) * tr d (a ++ .prop (ext + k) :: c) -
          tr d (a ++ .prop (ext + k) :: .prop (ext + k) :: c) -
            tr d (a ++ .prop (ext + k) :: .site (.vec k) :: .prop (ext + k) :: c) := by
    have e1 := trace_site isForm (algebraMap ℝ (Fld 4) d) (v := ext) (v₁ := ext + k) (v₂ := k)
      (x := 1) (y := -1) (fun w => by rw [isForm.add]; ring) (a ++ [.prop (ext + k)])
        (.prop (ext + k) :: c) (fun q => by
          have := hp q
          simpa only [countF_append, countF_prop, countF_nil, add_zero] using this)
    have e2 := trace_momentum isForm (algebraMap ℝ (Fld 4) d) (ext + k) a c (fun q => by
      have := hp q
      simpa only [countF_append, countF_prop] using this)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e1
    rw [tr, e1, e2]
    ring
  have x1 := he (k := k₁) (a := [.site (σ 0)]) (c := .site (σ 1) :: .prop (ext + k₃) ::
    .site (σ 2) :: tail y z) (hO.pairs fun q => .inl (by
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega))
  have x3 := he (k := k₃) (a := [.site (σ 0), .prop (ext + k₁), .site (σ 1)])
    (c := .site (σ 2) :: tail y z) (hO.pairs fun q => .inl (by
    simp only [tail, List.cons_append, List.nil_append, countF_site, countF_prop,
      countF_nil, one_vec]; omega))
  have l4 : ell M 4 = lineD dotV (ext + k₁) := (isLines hM).four
  have l5 : ell M 5 = lineD dotV (ext + k₃) := (isLines hM).five
  simp only [← l4, ← l5, List.cons_append, List.nil_append] at v0 v1 v2 w1 w3 u1 u3 x1 x3
  -- the words without inner photon
  have mt : tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) ::
    .site (σ 2) :: tail y z) ∈ Outside M := tr_mem (.site h.zero c1)
  have m1 : tr d (.site (σ 0) :: .prop (ext + k₁) :: .prop (ext + k₁) :: .site (σ 1) ::
    .prop (ext + k₃) :: .site (σ 2) :: tail y z) ∈ Outside M := tr_mem (.site h.zero (.prop p1 c1))
  have m3 : tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) ::
    .prop (ext + k₃) :: .site (σ 2) :: tail y z) ∈ Outside M :=
      tr_mem (.site h.zero (.prop p1 (.site h.one (.prop p3 c3))))
  have j1 : tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (.vec k₁) :: .prop (ext + k₁) ::
    .site (σ 1) :: .prop (ext + k₃) :: .site (σ 2) :: tail y z) ∈ Outside M :=
      tr_mem (.site h.zero (.prop p1 (.site s1 c1)))
  have j3 : tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) ::
    .site (.vec k₃) :: .prop (ext + k₃) :: .site (σ 2) :: tail y z) ∈ Outside M :=
      tr_mem (.site h.zero (.prop p1 (.site h.one (.prop p3 (.site s3 c3)))))
  rw [x1] at u1
  rw [x3] at u3
  simp only [term_eq, sub_ix, sub_sl, sub_el, sub_low, hO.five, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, List.cons_append,
    List.nil_append, Int.cast_one, Int.cast_neg, Int.cast_ofNat, counterTerms, vertexCounter,
    selfCounter, treeTerm, insTerms, massTerms]
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) ::
    .site (σ 2) :: tail y z) = Wt at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .prop (ext + k₁) :: .site (σ 1) ::
    .prop (ext + k₃) :: .site (σ 2) :: tail y z) = W1 at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) ::
    .prop (ext + k₃) :: .site (σ 2) :: tail y z) = W3 at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (.vec k₁) :: .prop (ext + k₁) ::
    .site (σ 1) :: .prop (ext + k₃) :: .site (σ 2) :: tail y z) = I1 at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) ::
    .site (.vec k₃) :: .prop (ext + k₃) :: .site (σ 2) :: tail y z) = I3 at *
  generalize tr d (.site (.idx 5) :: .prop rU :: .site (σ 0) :: .prop rU :: .site (.idx 5) ::
    .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) :: .site (σ 2) :: tail y z) = V0 at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (.idx 5) :: .prop rU ::
    .site (σ 1) :: .prop rU :: .site (.idx 5) :: .prop (ext + k₃) :: .site (σ 2) ::
    tail y z) = V1 at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) ::
    .site (.idx 5) :: .prop rU :: .site (σ 2) :: .prop rU :: .site (.idx 5) ::
    tail y z) = V2 at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (.idx 5) :: .prop (ext + rU) ::
    .site (.idx 5) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) :: .site (σ 2) ::
    tail y z) = Y1 at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (.idx 5) :: .prop rU ::
    .site (.vec k₁) :: .prop rU :: .site (.idx 5) :: .prop (ext + k₁) :: .site (σ 1) ::
    .prop (ext + k₃) :: .site (σ 2) :: tail y z) = Z1 at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) ::
    .site (.idx 5) :: .prop (ext + rU) :: .site (.idx 5) :: .prop (ext + k₃) :: .site (σ 2) ::
    tail y z) = Y3 at *
  generalize tr d (.site (σ 0) :: .prop (ext + k₁) :: .site (σ 1) :: .prop (ext + k₃) ::
    .site (.idx 5) :: .prop rU :: .site (.vec k₃) :: .prop rU :: .site (.idx 5) ::
    .prop (ext + k₃) :: .site (σ 2) :: tail y z) = Z3 at *
  -- the subtracted terms and the sums on the right
  simp only [mul_add, map_add, mul_zero, map_zero, add_zero]
  have hd2 : (d - 2 : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hd.1] : d - 2 ≠ 0)
  have hd3 : (d - 3 : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hd.1] : d - 3 ≠ 0)
  have hd4 : (d - 4 : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hd.1] : d - 4 ≠ 0)
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hd.1] : d ≠ 0)
  have kt := value_cube hM hd (Subalgebra.mul_mem _ hP mt)
  have k1 := value_cube hM hd (Subalgebra.mul_mem _ hP4 m1)
  have k3 := value_cube hM hd (Subalgebra.mul_mem _ hP5 m3)
  have q1 := value_cube hM hd (Subalgebra.mul_mem _ hP4 j1)
  have q3 := value_cube hM hd (Subalgebra.mul_mem _ hP5 j3)
  have kl := value_last hM hd (Subalgebra.mul_mem _ hP mt)
  have st := value_shift_rest hM hd (Subalgebra.mul_mem _ hP mt)
  have s1 := value_shift_rest hM hd (Subalgebra.mul_mem _ hP4 m1)
  have s3 := value_shift_rest hM hd (Subalgebra.mul_mem _ hP5 m3)
  rw [show P * (ell M 4)⁻¹ * (ell M 4 * Wt - W1 - I1) * (ell M 12)⁻¹ = P * Wt * (ell M 12)⁻¹ -
    P * (ell M 4)⁻¹ * W1 * (ell M 12)⁻¹ - P * (ell M 4)⁻¹ * I1 * (ell M 12)⁻¹ by
      field_simp, map_sub, map_sub] at u1
  rw [show P * (ell M 5)⁻¹ * (ell M 5 * Wt - W3 - I3) * (ell M 12)⁻¹ = P * Wt * (ell M 12)⁻¹ -
    P * (ell M 5)⁻¹ * W3 * (ell M 12)⁻¹ - P * (ell M 5)⁻¹ * I3 * (ell M 12)⁻¹ by
      field_simp, map_sub, map_sub] at u3
  have t0 : x * (1 * V0 * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * ((ell M 12)⁻¹ * ((ell M 4)⁻¹ *
      ((ell M 5)⁻¹ * 1)))))) =
      P * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * V0 := by
    rw [hPd]; ring
  have t1 : x * (1 * V1 * ((ell M 3)⁻¹ * ((ell M 4)⁻¹ * ((ell M 12)⁻¹ * ((ell M 12)⁻¹ *
      ((ell M 5)⁻¹ * 1)))))) =
      P * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * V1 := by
    rw [hPd]; ring
  have t2 : x * (1 * V2 * ((ell M 3)⁻¹ * ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * ((ell M 12)⁻¹ *
      ((ell M 12)⁻¹ * 1)))))) =
      P * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * V2 := by
    rw [hPd]; ring
  have t3 : x * (1 * Y1 * ((ell M 3)⁻¹ * ((ell M 4)⁻¹ * ((ell M 6)⁻¹ * ((ell M 4)⁻¹ *
      ((ell M 5)⁻¹ * 1)))))) =
      P * (ell M 4)⁻¹ * ((ell M 3)⁻¹ * (ell M 6)⁻¹) * Y1 := by
    rw [hPd]; ring
  have t4 : x * (-1 * Z1 * ((ell M 3)⁻¹ * ((ell M 4)⁻¹ * ((ell M 12)⁻¹ * ((ell M 12)⁻¹ *
      ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * 1))))))) =
      -(P * (ell M 4)⁻¹ * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * Z1) := by
    rw [hPd]; ring
  have t5 : x * (1 * Y3 * ((ell M 3)⁻¹ * ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * ((ell M 6)⁻¹ *
      ((ell M 5)⁻¹ * 1)))))) =
      P * (ell M 5)⁻¹ * ((ell M 3)⁻¹ * (ell M 6)⁻¹) * Y3 := by
    rw [hPd]; ring
  have t6 : x * (-1 * Z3 * ((ell M 3)⁻¹ * ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * ((ell M 12)⁻¹ *
      ((ell M 12)⁻¹ * ((ell M 5)⁻¹ * 1))))))) =
      -(P * (ell M 5)⁻¹ * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * Z3) := by
    rw [hPd]; ring
  have t7 : x * (-4 * Wt * ((ell M 3)⁻¹ * ((ell M 6)⁻¹ * ((ell M 6)⁻¹ * ((ell M 4)⁻¹ *
      ((ell M 5)⁻¹ * 1)))))) =
      (-4 : ℝ) • (P * Wt * ((ell M 3)⁻¹ * ((ell M 6)⁻¹ * (ell M 6)⁻¹))) := by
    rw [hPd, Algebra.smul_def, map_neg, map_ofNat]; ring
  have r0 : x * (1 * Wt * ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * ((ell M 12)⁻¹ * ((ell M 12)⁻¹ *
      ((ell M 12)⁻¹ * 1)))))) =
      P * Wt * (ell M 12)⁻¹ ^ 3 := by
    rw [hPd]; ring
  have r1 : x * (1 * I1 * ((ell M 4)⁻¹ * ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * ((ell M 12)⁻¹ *
      ((ell M 12)⁻¹ * ((ell M 12)⁻¹ * 1))))))) =
      P * (ell M 4)⁻¹ * I1 * (ell M 12)⁻¹ ^ 3 := by
    rw [hPd]; ring
  have r2 : x * (1 * I3 * ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * ((ell M 5)⁻¹ * ((ell M 12)⁻¹ *
      ((ell M 12)⁻¹ * ((ell M 12)⁻¹ * 1))))))) =
      P * (ell M 5)⁻¹ * I3 * (ell M 12)⁻¹ ^ 3 := by
    rw [hPd]; ring
  have r3 : x * (1 * Wt * ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * ((ell M 6)⁻¹ * 1)))) =
      P * Wt * (ell M 6)⁻¹ := by
    rw [hPd]; ring
  have r4 : x * (1 * W1 * ((ell M 4)⁻¹ * ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * ((ell M 6)⁻¹ * 1))))) =
      P * (ell M 4)⁻¹ * W1 * (ell M 6)⁻¹ := by
    rw [hPd]; ring
  have r5 : x * (1 * W3 * ((ell M 4)⁻¹ * ((ell M 5)⁻¹ * ((ell M 5)⁻¹ * ((ell M 6)⁻¹ * 1))))) =
      P * (ell M 5)⁻¹ * W3 * (ell M 6)⁻¹ := by
    rw [hPd]; ring
  rw [t0, t1, t2, t3, t4, t5, t6, t7, r0, r1, r2, r3, r4, r5, st, s1, s3, kt, k1, k3, map_neg,
    map_neg, map_smul, Complex.real_smul, kl, kt]
  rw [kt, k1, q1] at u1
  rw [kt, k3, q3] at u3
  push_cast at v0 v1 v2 w1 w3 u1 u3
  generalize val M d (P * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * V0) = a₀
    at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * V1) = a₁
    at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * V2) = a₂
    at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * (ell M 4)⁻¹ * ((ell M 3)⁻¹ * (ell M 6)⁻¹) * Y1) = b₁
    at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * (ell M 5)⁻¹ * ((ell M 3)⁻¹ * (ell M 6)⁻¹) * Y3) = b₃
    at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * (ell M 4)⁻¹ * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * Z1) = c₁
    at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * (ell M 5)⁻¹ * ((ell M 3)⁻¹ * ((ell M 12)⁻¹ * (ell M 12)⁻¹)) * Z3) = c₃
    at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * Wt * (ell M 12)⁻¹ ^ 3) = t at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * (ell M 4)⁻¹ * W1 * (ell M 12)⁻¹ ^ 3) = t₁ at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * (ell M 5)⁻¹ * W3 * (ell M 12)⁻¹ ^ 3) = t₃ at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * (ell M 4)⁻¹ * I1 * (ell M 12)⁻¹ ^ 3) = i₁ at v0 v1 v2 w1 w3 u1 u3 ⊢
  generalize val M d (P * (ell M 5)⁻¹ * I3 * (ell M 12)⁻¹ ^ 3) = i₃ at v0 v1 v2 w1 w3 u1 u3 ⊢
  rw [treeCoef, slashCoef, shellCoef]
  push_cast
  linear_combination (norm := (field_simp; ring)) (1 / (d * (d - 4)) : ℂ) *
    (v0 + v1 + v2 - w1 - w3) + (1 / (2 * (d - 3)) : ℂ) * (u1 + u3)

end Counter

section Loop

variable {M d : ℝ}

/-- A closed loop to which the reduction applies: five indices, and no inner photon. -/
structure Good (a : Term) : Prop where
  word : HasF Plain a.word
  five : ∀ q, countF q a.word = if q < 5 then 1 else 0
  den : ∀ i ∈ a.den, ∃ h : i < 13, rowU ⟨i, h⟩ 3 = 0

theorem good_loops : ∀ a ∈ loops lU, Good a := by
  have h1 : Plain lU := plain (by decide)
  have h2 : Plain (lU + k₁) := plain (by decide)
  have h3 : Plain (lU + k₃) := plain (by decide)
  have hd : ∀ i ∈ [9, 10, 11], ∃ h : i < 13, rowU ⟨i, h⟩ 3 = 0 := by decide
  have hp (v : Mom) (h : v = lU ∨ v = lU + k₁ ∨ v = lU + k₃) : Plain v := by
    rcases h with rfl | rfl | rfl <;> assumption
  intro a ha
  simp only [loops, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, fun q => ?_, fun i hq => hd i ?_⟩
    · refine ⟨fun v hv => by simp [ix] at hv, fun v hv => hp v ?_⟩
      simp only [ix, List.mem_cons, reduceCtorEq, Factor.prop.injEq, List.not_mem_nil, or_false,
        false_or] at hv
      tauto
    · simp only [ix, countF_site, countF_prop, countF_nil, one_idx]
      split_ifs <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      omega

/-- The value for a list of open lines, with one closed loop. -/
noncomputable def valueL (d M : ℝ) (A L : List Term) : ℂ :=
  ((A.flatMap fun a => L.flatMap fun b => ends.map fun e => ((a.word,
    ⟨a.coef * b.coef * e.coef, b.word ++ e.word, [0, 1, 2] ++ a.den ++ b.den⟩) :
      List (Factor Mom) × Term)).map (valueU d M)).sum

/-- One term: a function without inner photon and the letters in the place of the indices. -/
structure Piece (M : ℝ) where
  x : Fld 4
  σ : ℕ → Letter Mom
  y : Letter Mom
  z : Letter Mom
  out : x ∈ Outside M
  plain : PlainOuter σ y z

/-- The value of a term for a list of open lines. -/
noncomputable def Piece.val (d : ℝ) (j : Piece M) (L : List Term) : ℂ :=
  LoopC.val M d (j.x * (L.map (term M d j.σ j.y j.z)).sum)

/-- The open lines of the list only contain lines of the union. -/
def Fine (L : List Term) : Prop := ∀ b ∈ L, ∀ i ∈ b.den, i < 13

instance (L : List Term) : Decidable (Fine L) :=
  inferInstanceAs (Decidable (∀ b ∈ L, ∀ i ∈ b.den, i < 13))

theorem count_site (q : ℕ) (z : Letter Mom) (w : List (Letter Mom)) :
    count q (z :: w) = one q z + count q w := count_append q [z] w

/-- The letters of a term of the product of two traces. -/
theorem plainOuter_of {σ : ℕ → Letter Mom} {N : ℕ → ℕ} (hN : ∀ q, N q = if q < 5 then 1 else 0)
    (h1 : ∀ q, N q = 0 → σ q = .idx q) (h2 : ∀ q v, σ q = .vec v → Plain v)
    (h3 : ∀ w : List (Letter Mom), (∀ q, N q + count q w = 0 ∨ N q + count q w = 2) →
      Paired (w.map (Letter.sub σ))) {i j : ℕ} (hij : (i = 4 ∧ j = 3) ∨ (i = 3 ∧ j = 4)) :
    PlainOuter σ (σ i) (σ j) := by
  have h5 : σ 5 = .idx 5 := h1 5 (by rw [hN]; rfl)
  have hp (q : ℕ) : Has Plain [σ q] := fun v hv => h2 q v (List.mem_singleton.1 hv).symm
  have a1 := h3 [.idx 0, .idx 1, .idx 2, .idx i, .idx j] fun q => by
    simp only [count_site, one_idx, count_nil, hN]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega
  have a2 := h3 [.idx 5, .idx 5, .idx 0, .idx 1, .idx 2, .idx i, .idx j] fun q => by
    simp only [count_site, one_idx, count_nil, hN]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega
  refine ⟨⟨h5, ?_, fun q => ?_⟩, hp 0, hp 1, hp 2, hp i, hp j⟩
  · have := a2 5
    simp only [List.map_cons, List.map_nil, Letter.sub, count_site, count_nil, h5, one_idx,
      ite_true] at this
    omega
  · have := a1 q
    simp only [List.map_cons, List.map_nil, Letter.sub, count_site, count_nil] at this
    omega

theorem sum_map_diff {ι : Type*} (f g : ι → Fld 4) (L : List ι) :
    (L.map fun b => f b - g b).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A sum over letters is a sum of terms. -/
theorem exists_letters {c : Fld 4} (hc : c ∈ Outside M) : ∀ K : List (Fld 4 × (ℕ → Letter Mom)),
    (∀ t ∈ K, t.1 ∈ Outside M ∧ PlainOuter t.2 (t.2 4) (t.2 3) ∧
      PlainOuter t.2 (t.2 3) (t.2 4)) →
    ∃ J : List (Piece M), ∀ L : List Term, (J.map fun j => j.val d L).sum =
      val M d (c * (L.map fun b => (K.map fun t => t.1 *
        (term M d t.2 (t.2 4) (t.2 3) b - term M d t.2 (t.2 3) (t.2 4) b)).sum).sum)
  | [], _ => ⟨[], fun L => by simp⟩
  | t :: K, h => by
    obtain ⟨J, hJ⟩ := exists_letters hc K fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨h1, h2, h3⟩ := h t List.mem_cons_self
    have hx := Subalgebra.mul_mem _ hc h1
    refine ⟨⟨c * t.1, t.2, _, _, hx, h2⟩ :: ⟨-(c * t.1), t.2, _, _, Subalgebra.neg_mem _ hx, h3⟩ ::
      J, fun L => ?_⟩
    simp only [List.map_cons, List.sum_cons]
    rw [hJ, Piece.val, Piece.val, ← map_add, ← map_add, List.sum_map_add, List.sum_map_mul_left,
      sum_map_diff]
    congr 1
    ring

/-- The value for one closed loop. -/
theorem valueL_one (hM : 0 < M) (hd : d ∈ Dims) {a : Term} (ha : ∀ i ∈ a.den, i < 13)
    {K : List (Fld 4 × (ℕ → Letter Mom))} (hK : ∀ w, twoWord (algebraMap ℝ (Fld 4) d) dotV
      (algebraMap ℝ (Fld 4) M) 1 a.word w = (K.map fun t => t.1 * tr d (w.map
        (Factor.sub t.2))).sum) : ∀ L : List Term, Fine L → valueL d M [a] L =
          val M d (a.coef * (([0, 1, 2] ++ a.den).map fun i => (ell M i)⁻¹).prod *
            (L.map fun b => (K.map fun t => t.1 * (term M d t.2 (t.2 4) (t.2 3) b -
              term M d t.2 (t.2 3) (t.2 4) b)).sum).sum)
  | [], _ => by simp [valueL]
  | b :: L, h => by
    have ih := valueL_one hM hd ha hK L fun s hs => h s (List.mem_cons_of_mem _ hs)
    have hb : ∀ i ∈ [0, 1, 2] ++ a.den ++ b.den, i < 13 := fun i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · rcases List.mem_append.1 hi with hi | hi
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega
        · exact ha i hi
      · exact h b List.mem_cons_self i hi
    -- one value
    have e (n : ℤ) (i j : ℕ) : valueU d M (a.word, ⟨a.coef * b.coef * n, b.word ++
        [.prop ext, ix i, ix j, .prop ext], [0, 1, 2] ++ a.den ++ b.den⟩) =
          val M d (a.coef * (([0, 1, 2] ++ a.den).map fun i => (ell M i)⁻¹).prod *
            (n * (K.map fun t => t.1 * term M d t.2 (t.2 i) (t.2 j) b).sum)) := by
      have e1 : (K.map fun t => t.1 * term M d t.2 (t.2 i) (t.2 j) b).sum =
          b.coef * (b.den.map fun i => (ell M i)⁻¹).prod * (K.map fun t => t.1 * tr d
            ((b.word ++ [.prop ext, ix i, ix j, .prop ext]).map (Factor.sub t.2))).sum := by
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
        rw [term_eq, List.map_append]
        change _ = _ * (t.1 * tr d (_ ++ tail (t.2 i) (t.2 j)))
        ring
      rw [valueU_eq hM (irr_of_dims hd) (by linarith [hd.1]) hb, e1, ← hK]
      refine congrArg _ ?_
      change ((a.coef * b.coef * n : ℤ) : Fld 4) * twoWord (algebraMap ℝ (Fld 4) d) dotV
        (algebraMap ℝ (Fld 4) M) 1 a.word _ * _ = _
      rw [List.map_append, List.prod_append]
      push_cast
      ring
    have e2 : valueL d M [a] (b :: L) = valueU d M (a.word, ⟨a.coef * b.coef * 1, b.word ++
        [.prop ext, ix 4, ix 3, .prop ext], [0, 1, 2] ++ a.den ++ b.den⟩) +
          (valueU d M (a.word, ⟨a.coef * b.coef * (-1), b.word ++
            [.prop ext, ix 3, ix 4, .prop ext], [0, 1, 2] ++ a.den ++ b.den⟩) +
              valueL d M [a] L) := by
      simp only [valueL, ends, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.sum_cons]
    rw [e2, e, e, ih, ← map_add, ← map_add, List.map_cons, List.sum_cons]
    refine congrArg _ ?_
    rw [show (K.map fun t => t.1 * (term M d t.2 (t.2 4) (t.2 3) b -
      term M d t.2 (t.2 3) (t.2 4) b)).sum = (K.map fun t => t.1 * term M d t.2 (t.2 4) (t.2 3) b -
        t.1 * term M d t.2 (t.2 3) (t.2 4) b).sum by simp only [mul_sub], sum_map_diff]
    push_cast
    ring

/-- **The closed loop is a sum over letters** in the place of its indices. -/
theorem exists_pieces (hM : 0 < M) (hd : d ∈ Dims) : ∀ A : List Term, (∀ a ∈ A, Good a) →
    ∃ J : List (Piece M), ∀ L, Fine L → valueL d M A L = (J.map fun j => j.val d L).sum
  | [], _ => ⟨[], fun L _ => by simp [valueL]⟩
  | a :: A, h => by
    obtain ⟨J, hJ⟩ := exists_pieces hM hd A fun s hs => h s (List.mem_cons_of_mem _ hs)
    have ha := h a List.mem_cons_self
    obtain ⟨K, hK, hs⟩ := twoWord_eq_sum (S := (Outside M).toSubring) (P := Plain)
      (closed_free (d := d)) (Subalgebra.algebraMap_mem (Outside M) M) 1 a.word ha.word
        fun q => by rw [ha.five]; split_ifs <;> omega
    have hc : (a.coef : Fld 4) * (([0, 1, 2] ++ a.den).map fun i => (ell M i)⁻¹).prod ∈
        Outside M := by
      refine Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.list_prod_mem _ ?_)
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have : ∃ h : i < 13, rowU ⟨i, h⟩ 3 = 0 := by
        rcases List.mem_append.1 hi with hi | hi
        · exact (by decide : ∀ i ∈ [0, 1, 2], ∃ h : i < 13, rowU ⟨i, h⟩ 3 = 0) i hi
        · exact ha.den i hi
      obtain ⟨h1, h2⟩ := this
      exact ell_outside (i := ⟨i, h1⟩) h2
    obtain ⟨J', hJ'⟩ := exists_letters (d := d) hc K fun t ht => by
      obtain ⟨h1, h2, h3, h4⟩ := hK t ht
      exact ⟨h1, plainOuter_of ha.five h2 h3 h4 (.inl ⟨rfl, rfl⟩),
        plainOuter_of ha.five h2 h3 h4 (.inr ⟨rfl, rfl⟩)⟩
    refine ⟨J' ++ J, fun L hL => ?_⟩
    rw [List.map_append, List.sum_append, hJ', ← hJ L hL,
      ← valueL_one hM hd (fun i hi => (ha.den i hi).1) hs L hL]
    simp only [valueL, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      List.sum_append]

/-- **The subtraction does not change the values.** -/
theorem subAt_eq_bareU (hM : 0 < M) (hd : d ∈ Dims) : subAt d M = bareU d M := by
  obtain ⟨J, hJ⟩ := exists_pieces hM hd (loops lU) good_loops
  have hf (L : List Term) (h : Fine L) : ((full lU L).map (valueU d M)).sum =
      (J.map fun j => j.val d L).sum := hJ L h
  have key : (J.map fun j => j.val d (List.ofFn (chord rU))).sum + shellCoef d *
      ((J.map fun j => j.val d [treeTerm [6]]).sum -
        (J.map fun j => j.val d (massTerms [6])).sum) =
        (J.map fun j => j.val d (lineTerms rU)).sum + treeCoef d *
          (J.map fun j => j.val d [treeTerm [12, 12, 12]]).sum + slashCoef d *
            (J.map fun j => j.val d (insTerms [12, 12, 12])).sum := by
    clear hJ hf
    induction J with
    | nil => simp
    | cons j J ih =>
      have h1 := chords_split (d := algebraMap ℝ (Fld 4) d) isForm (isLines hM) j.plain.toOuter
        dotV_ext
      have h2 := value_counter hM hd j.out j.plain
      have h3 : j.val d (List.ofFn (chord rU)) = j.val d (lineTerms rU) +
          j.val d (counterTerms rU) := by
        rw [Piece.val, Piece.val, Piece.val, ← map_add, ← mul_add]
        exact congrArg (fun y => LoopC.val M d (j.x * y)) h1
      have h4 : j.val d (counterTerms rU) = treeCoef d * j.val d [treeTerm [12, 12, 12]] +
          slashCoef d * j.val d (insTerms [12, 12, 12]) - shellCoef d *
            (j.val d [treeTerm [6]] - j.val d (massTerms [6])) := by
        simp only [Piece.val]
        rw [h2]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      simp only [List.map_cons, List.sum_cons]
      linear_combination ih + h3 + h4
  rw [subAt, combine, bareU, subTerms, treeTerms, slashTerms, hf _ (by decide), hf _ (by decide),
    hf _ (by decide), hf _ (by decide), hf _ (by decide), hf _ (by decide), key]

end Loop

end QED.FourLoop.LoopC

end
