/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Free
public import QED.Algebra.RowCert.LabelRun

/-!
# Two orders in `d - 4` for multipliers without `d`

The second variable `y` is `d - 4`. If the multipliers do not contain `y`, and the coefficients of
the relations and of the blocks have at most the degree one in `y`, then the polynomial of each
label is `c₀ + c₁ y`. It is zero if it vanishes modulo `y^2`. So a box with `E = 2` decides whether
a coefficient is exactly zero.

* `ByLabel.zeroBy`: **the test of a sum**. It is zero modulo `y^2`, or it is zero modulo `y` and the
  label satisfies a condition, for example that it converges;
* `ByLabel.degOk`: the degree of the blocks. The coefficients of the relations need no test, since
  they are `a + b x + c y` or `a x^k`;
* `labelTest_two`: the test gives a remainder with one factor `y`, which contains only labels with
  the condition.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert (rec_eq)

/-! ### The programs -/

/-- **The test of the sum `v` for the label `L`**: `isZ` accepts the sum, or `isZ₁` accepts it and
`conv` accepts the label. So `conv` is evaluated only for labels with a remainder. -/
noncomputable def ByLabel.zeroBy (isZ isZ₁ conv : Nat → Bool) (L v : Nat) : Bool :=
  cif isZ v then true else cif isZ₁ v then conv L else false

/-- The coefficients of the blocks have at most the degree one in the second variable. -/
def ByLabel.degOk (l : List (ℕ × Side)) : Bool :=
  l.all fun b => b.2.all fun u => u.2.all fun v => Nat.ble v.2.1 (nat_lit 1)

/-! ### The degree in the second variable -/

theorem lowY_iff {E : ℕ} {f : Pol2} : LowY E f ↔ ∀ j, E ≤ j → f.coeff j = 0 :=
  ⟨fun h j hj => Polynomial.ext fun i => by simpa [co] using h i j hj,
    fun h i j hj => by rw [co, h j hj, Polynomial.coeff_zero]⟩

/-- The product of a polynomial without `y` and one of the degree one. -/
theorem LowY.mul_two {f g : Pol2} (hf : LowY 1 f) (hg : LowY 2 g) : LowY 2 (f * g) := by
  rw [lowY_iff] at *
  intro j hj
  rw [Polynomial.coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have hp := mem_antidiagonal.1 hp
  by_cases h : 1 ≤ p.1
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem LowY.sub {E : ℕ} {f g : Pol2} (hf : LowY E f) (hg : LowY E g) : LowY E (f - g) := by
  rw [lowY_iff] at *
  exact fun j hj => by rw [Polynomial.coeff_sub, hf j hj, hg j hj, sub_zero]

theorem lowY_intCast (n : ℤ) : LowY 1 (n : Pol2) := fun i j hj => by
  have h := co_intCast_mul n 1 i j
  rw [mul_one] at h
  rw [h, co, Polynomial.coeff_one, ite_eq_right (by omega), Polynomial.coeff_zero, mul_zero]

theorem lowY_px_pow (k : ℕ) : LowY 1 (px ^ k) := by
  have h := (lowY_intCast 1).px_pow_mul k
  rwa [Int.cast_one, mul_one] at h

theorem lowY_py_pow {k : ℕ} (hk : k ≤ 1) : LowY 2 (py ^ k) := by
  rw [lowY_iff]
  intro j hj
  rw [py, Polynomial.coeff_X_pow, ite_eq_right (by omega)]

theorem LowY.mono {E E' : ℕ} {f : Pol2} (h : LowY E f) (hE : E ≤ E') : LowY E' f :=
  fun i j hj => h i j (hE.trans hj)

theorem lowY_wordPol (a : ℕ) : LowY 2 (wordPol a) := by
  have h1 : LowY 2 px := by simpa using (lowY_px_pow 1).mono one_le_two
  have h2 : LowY 2 py := by simpa using lowY_py_pow le_rfl
  exact ((lowY_intCast _).mono one_le_two).add
    (((lowY_intCast _).mul_two h1).add ((lowY_intCast _).mul_two h2))

/-- The coefficients of a relation have at most the degree one. -/
theorem lowY_of_terms : ∀ (T : Terms), ∀ t ∈ T.list, LowY 2 t.2
  | .nil, t, ht => by simp [Terms.list] at ht
  | .lin s a T, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact lowY_wordPol a
    · exact lowY_of_terms T t ht
  | .pw s a k T, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact (lowY_intCast _).mul_two ((lowY_px_pow k).mono one_le_two)
    · exact lowY_of_terms T t ht

theorem lowY_polP (f : ℤ → ℕ) {p : Poly} (h : ∀ v ∈ p, v.2.1 ≤ 1) : LowY 2 (polP f p) := by
  refine LowY.list_sum fun q hq => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
  exact (lowY_intCast _).mul_two ((lowY_px_pow _).mul_two (lowY_py_pow (h u hu)))

variable {P : Box} {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}

/-- The polynomial of a label has at most the degree one, for multipliers without `y`. -/
theorem lowY_totalF {B : Box} (hB : B.E = 1)
    (deg : ByLabel.degOk ((List.range m).flatMap l) = true) (n : ℕ) (r κ g : ℕ → ℕ) (L : ℕ) :
    LowY 2 (totalF B S l m (range n) r κ (fun j => B.pol (g j)) L) := by
  have hpol (w : ℕ) : LowY 1 (B.pol w) := hB ▸ LowY.pol B w
  rw [totalF_apply]
  refine (LowY.sum fun i hi => ?_).add (LowY.sum fun j _ => (hpol _).mul_two ?_)
  · rw [blockF, list_sum_apply]
    refine LowY.list_sum fun q hq => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    rw [Finsupp.smul_apply, smul_eq_mul, list_sum_apply]
    refine (hpol _).mul_two (LowY.list_sum fun q hq => ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    rw [Finsupp.single_apply]
    split_ifs
    · have hu' : ∀ v ∈ u.2, v.2.1 ≤ 1 := fun v hv => by
        have h1 := List.all_eq_true.1 deg b (List.mem_flatMap.2 ⟨i, by simpa using hi, hb⟩)
        exact Nat.le_of_ble_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h1 u hu) v hv)
      exact (lowY_polP _ hu').sub (lowY_polP _ hu')
    · exact .zero 2
  · rw [relF_apply]
    refine LowY.list_sum fun q hq => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    split_ifs
    · exact lowY_of_terms _ t ht
    · exact .zero 2

/-- **The test with two orders.** The polynomial of an accepted label is zero, or it is a multiple
of `y` and the label satisfies `conv`. -/
theorem labelTest_two (hP : P.ok = true) (two : P.E = 2)
    (deg : ByLabel.degOk ((List.range m).flatMap l) = true) (conv : ℕ → Bool) :
    LabelTest P P.free S l m ByLabel.R20
      (ByLabel.zeroBy P.cfg.isZ P.free.cfg.isZ (ByLabel.zeroR conv)) fun L => conv L = true := by
  intro n r κ g _ L _ v hz hv
  rw [ByLabel.zeroBy, rec_eq, rec_eq] at hz
  split_ifs at hz with h1 h2
  · have h3 := hv.of_isZ hP h1
    rw [two] at h3
    rw [(lowY_totalF rfl deg n r κ g L).eq_zero h3]
    exact ⟨dvd_zero _, fun h => absurd rfl h⟩
  · refine ⟨(hv.free hP).of_isZ (Box.free_ok hP) h2, fun _ => ?_⟩
    rwa [ByLabel.zeroR, CompactCert.force_eq, Nat.sub_eq, Nat.add_sub_cancel_left] at hz

end QED.Algebra.RowCert

end
