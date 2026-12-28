/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.LabelTwo

/-!
# Three orders in `d - 4` for multipliers of the degree one

The second variable `y` is `d - 4`. If the multipliers have the form `a + b y`, and the
coefficients of the relations and of the blocks have at most the degree one in `y`, then the
polynomial of each label is `c₀ + c₁ y + c₂ y^2`. It is zero if it vanishes modulo `y^3`. So a box
with `E = 3` decides whether a coefficient is exactly zero.

* `Box.withE`: the box with another number of orders;
* `Box.cfgTo`, `IsMul.norm_to`: the tests of the multipliers for the box `P.withE e`, in the
  arithmetic of the box `P`. For `e = 1` this is `Box.cfgFree`;
* `labelTest_three`: the test `zeroBy` for multipliers with two orders in a box with three. The
  polynomial of a label is zero, or it is a multiple of `y^2` and the label satisfies a condition.
-/

@[expose] public section

open Finset

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert

/-! ### The boxes -/

/-- The box with `e` powers of the second variable. -/
def Box.withE (P : Box) (e : ℕ) : Box := ⟨P.W, P.H, P.D, P.S, e⟩

/-- The configuration of the box `P` for multipliers of the box `P.withE e`. -/
def Box.cfgTo (P : Box) (e : ℕ) : Cfg where
  M := P.cfg.M
  M2 := P.cfg.M2
  mask := (P.withE e).cfg.mask
  bias := (P.withE e).cfg.bias
  comp := Nat.add (Nat.mul T64 (Nat.sub
    (Nat.shiftLeft (nat_lit 1) (Nat.mul (Nat.mul P.W P.S) P.E))
    (Nat.mul (Nat.shiftLeft (nat_lit 1) (Nat.pred P.H)) (P.withE e).ones))) (nat_lit 33554432)
  X := P.cfg.X
  Y := P.cfg.Y
  Z := P.cfg.Z

variable {P : Box} {e : ℕ}

theorem Box.withE_ok (h : P.ok = true) (he : 1 ≤ e) : (P.withE e).ok = true := by
  simp only [Box.ok, Box.withE, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, Nat.ble_eq_true_of_le he⟩

theorem Box.withE_md_dvd (he : e ≤ P.E) : (P.withE e).md ∣ P.md :=
  pow_dvd_pow 2 (Nat.mul_le_mul_left (P.W * P.S) he)

/-- **Every number gives a multiplier with `e` orders**, in the arithmetic of a box with at least
`e` orders. -/
theorem IsMul.norm_to (h : P.ok = true) (h1 : 1 ≤ e) (he : e ≤ P.E) (g : ℕ) :
    IsMul P ((P.cfgTo e).norm g) ((P.withE e).pol g) := by
  have h' := Box.withE_ok h h1
  obtain ⟨hH, hHW, -, hD, hDS, -⟩ := Box.dims h
  have hle : (P.withE e).md ≤ P.md := Nat.le_of_dvd (pow_pos two_pos _) (Box.withE_md_dvd he)
  have hb : 2 ^ (P.H - 1) * (P.withE e).ones < (P.withE e).md := (Box.ones_lt h'
    (Nat.pow_lt_pow_right one_lt_two (show P.H - 1 < P.W by omega))).2
  have e0 : (P.cfgTo e).norm g = T64 * ((((2 ^ P.H - 1) * (P.withE e).ones) &&& (g / T64)) +
      (P.md - 2 ^ (P.H - 1) * (P.withE e).ones)) + (33554432 + g % 16777216) := by
    have h1 := land_split (p := 64) (a := 2 ^ 24 - 1) (by norm_num)
      ((2 ^ P.H - 1) * (P.withE e).ones) g
    have h2 : (2 ^ 24 - 1) &&& g = g % 2 ^ 24 := by
      rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    rw [h2] at h1
    have h3 : (P.cfgTo e).norm g =
      ((T64 * ((1 <<< P.H).pred * (P.withE e).ones) + 16777215) &&& g) +
        (T64 * (1 <<< (P.W * P.S * P.E) - (1 <<< P.H.pred) * (P.withE e).ones) + 33554432) := rfl
    rw [h3, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pred_eq_sub_one,
      Nat.pred_eq_sub_one, add_comm (T64 * _) 16777215]
    norm_num at h1
    rw [T64_eq, h1, Box.md]
    ring
  have e1 : (P.cfgTo e).norm g / T64 = (((2 ^ P.H - 1) * (P.withE e).ones) &&& (g / T64)) +
      (P.md - 2 ^ (P.H - 1) * (P.withE e).ones) := by
    rw [e0]; simp only [T64_eq]; omega
  have e2 : (P.cfgTo e).norm g % T64 = 33554432 + g % 16777216 := by
    rw [e0]; simp only [T64_eq]; omega
  have hl : ((2 ^ P.H - 1) * (P.withE e).ones) &&& (g / T64) < (P.withE e).md := lt_of_le_of_lt
    Nat.and_le_left (Box.ones_lt h' (lt_of_lt_of_le (Nat.sub_lt (pow_pos two_pos _) one_pos)
      (Nat.pow_le_pow_right two_pos (show P.H ≤ P.W by omega)))).2
  have h4 := IsMul.norm h' g
  refine ⟨by rw [e1]; omega, by rw [e1]; omega, by rw [e2]; omega, by rw [e2]; omega, ?_,
    h4.bound, h4.supp⟩
  have h5 : P.large ((P.withE e).pol g) =
      ((((2 ^ P.H - 1) * (P.withE e).ones) &&& (g / T64) : ℕ) : ℤ) -
        ((2 ^ (P.H - 1) * (P.withE e).ones : ℕ) : ℤ) := Box.large_pol h' g
  rw [e1, h5, Nat.cast_add, Nat.cast_sub (hb.le.trans hle)]
  exact Int.modEq_iff_dvd.2 ⟨-1, by ring⟩

/-- A number for the box `P` stands for the same polynomial in a box with fewer orders. -/
theorem IsNum.withE (he : e ≤ P.E) {a : ℕ} {f : Pol2} (ha : IsNum P a f) :
    IsNum (P.withE e) a f where
  val := ha.val.of_dvd (Int.natCast_dvd_natCast.2 (Box.withE_md_dvd he))
  bound := ha.bound
  supp := ha.supp

/-! ### The degree in the second variable -/

/-- The product of two polynomials of the degree one. -/
theorem LowY.mul_three {f g : Pol2} (hf : LowY 2 f) (hg : LowY 2 g) : LowY 3 (f * g) := by
  rw [lowY_iff] at *
  intro j hj
  rw [Polynomial.coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have hp := mem_antidiagonal.1 hp
  by_cases h : 2 ≤ p.1
  · rw [hf _ h, zero_mul]
  · rw [hg _ (by omega), mul_zero]

variable {S : Sys} {l : ℕ → List (ℕ × Side)} {m : ℕ}

/-- The polynomial of a label has at most the degree two, for multipliers of the degree one. -/
theorem lowY_totalF_three {B : Box} (hB : B.E = 2)
    (deg : ByLabel.degOk ((List.range m).flatMap l) = true) (n : ℕ) (r κ g : ℕ → ℕ) (L : ℕ) :
    LowY 3 (totalF B S l m (range n) r κ (fun j => B.pol (g j)) L) := by
  have hpol (w : ℕ) : LowY 2 (B.pol w) := hB ▸ LowY.pol B w
  rw [totalF_apply]
  refine (LowY.sum fun i hi => ?_).add (LowY.sum fun j _ => (hpol _).mul_three ?_)
  · rw [blockF, list_sum_apply]
    refine LowY.list_sum fun q hq => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    rw [Finsupp.smul_apply, smul_eq_mul, list_sum_apply]
    refine (hpol _).mul_three (LowY.list_sum fun q hq => ?_)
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

/-- **The test with three orders.** The polynomial of an accepted label is zero, or it is a
multiple of `y^2` and the label satisfies `conv`. -/
theorem labelTest_three (hP : P.ok = true) (three : P.E = 3)
    (deg : ByLabel.degOk ((List.range m).flatMap l) = true) (conv : ℕ → Bool) :
    LabelTest P (P.withE 2) S l m ByLabel.R20
      (ByLabel.zeroBy P.cfg.isZ (P.withE 2).cfg.isZ (ByLabel.zeroR conv))
        fun L => conv L = true := by
  intro n r κ g _ L _ v hz hv
  rw [ByLabel.zeroBy, rec_eq, rec_eq] at hz
  split_ifs at hz with h1 h2
  · have h3 := hv.of_isZ hP h1
    rw [three] at h3
    rw [(lowY_totalF_three rfl deg n r κ g L).eq_zero h3]
    exact ⟨dvd_zero _, fun h => absurd rfl h⟩
  · refine ⟨(hv.withE (by omega)).of_isZ (Box.withE_ok hP one_le_two) h2, fun _ => ?_⟩
    rwa [ByLabel.zeroR, CompactCert.force_eq, Nat.sub_eq, Nat.add_sub_cancel_left] at hz

end QED.Algebra.RowCert

end
