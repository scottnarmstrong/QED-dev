/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Algebra.RowCert.Num

/-!
# Multipliers without the second variable

The second variable `y` stands for `d - 4`. A box `P` does the arithmetic modulo `y^E`. The box
`P.free` is the same box with `E = 1`, and its polynomials do not contain `y`. With the
configuration `P.cfgFree` the tests of the multipliers accept only numbers for such polynomials.

* `Box.free`, `Box.cfgFree`: the box and the configuration;
* `IsMul.norm_free`: every accepted number stands for a polynomial of the box `P.free`, in the
  arithmetic of the box `P`;
* `IsNum.free`: a number for the box `P` has the same meaning for the box `P.free`.
-/

@[expose] public section

namespace QED.Algebra.RowCert

open QED.Algebra.CompactCert

/-- The box with one power of the second variable. -/
def Box.free (P : Box) : Box := ⟨P.W, P.H, P.D, P.S, nat_lit 1⟩

/-- The configuration of the box `P` for multipliers without the second variable. -/
def Box.cfgFree (P : Box) : Cfg where
  M := P.cfg.M
  M2 := P.cfg.M2
  mask := P.free.cfg.mask
  bias := P.free.cfg.bias
  comp := Nat.add (Nat.mul T64 (Nat.sub
    (Nat.shiftLeft (nat_lit 1) (Nat.mul (Nat.mul P.W P.S) P.E))
    (Nat.mul (Nat.shiftLeft (nat_lit 1) (Nat.pred P.H)) P.free.ones))) (nat_lit 33554432)
  X := P.cfg.X
  Y := P.cfg.Y
  Z := P.cfg.Z

variable {P : Box}

theorem Box.free_ok (h : P.ok = true) : P.free.ok = true := by
  simp only [Box.ok, Box.free, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.1, rfl⟩

theorem Box.free_md_dvd (h : P.ok = true) : P.free.md ∣ P.md := by
  obtain ⟨-, -, -, -, -, hE⟩ := Box.dims h
  exact pow_dvd_pow 2 (Nat.mul_le_mul_left (P.W * P.S) hE)

/-- **Every number gives a multiplier without `y`.** -/
theorem IsMul.norm_free (h : P.ok = true) (g : ℕ) :
    IsMul P (P.cfgFree.norm g) (P.free.pol g) := by
  have h' := Box.free_ok h
  obtain ⟨hH, hHW, -, hD, hDS, -⟩ := Box.dims h
  have hle : P.free.md ≤ P.md := Nat.le_of_dvd (pow_pos two_pos _) (Box.free_md_dvd h)
  have hb : 2 ^ (P.H - 1) * P.free.ones < P.free.md := (Box.ones_lt h'
    (Nat.pow_lt_pow_right one_lt_two (show P.H - 1 < P.W by omega))).2
  have e : P.cfgFree.norm g = T64 * ((((2 ^ P.H - 1) * P.free.ones) &&& (g / T64)) +
      (P.md - 2 ^ (P.H - 1) * P.free.ones)) + (33554432 + g % 16777216) := by
    have h1 := land_split (p := 64) (a := 2 ^ 24 - 1) (by norm_num)
      ((2 ^ P.H - 1) * P.free.ones) g
    have h2 : (2 ^ 24 - 1) &&& g = g % 2 ^ 24 := by
      rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
    rw [h2] at h1
    have h3 : P.cfgFree.norm g =
      ((T64 * ((1 <<< P.H).pred * P.free.ones) + 16777215) &&& g) +
        (T64 * (1 <<< (P.W * P.S * P.E) - (1 <<< P.H.pred) * P.free.ones) + 33554432) := rfl
    rw [h3, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pred_eq_sub_one,
      Nat.pred_eq_sub_one, add_comm (T64 * _) 16777215]
    norm_num at h1
    rw [T64_eq, h1, Box.md]
    ring
  have e1 : P.cfgFree.norm g / T64 = (((2 ^ P.H - 1) * P.free.ones) &&& (g / T64)) +
      (P.md - 2 ^ (P.H - 1) * P.free.ones) := by
    rw [e]; simp only [T64_eq]; omega
  have e2 : P.cfgFree.norm g % T64 = 33554432 + g % 16777216 := by
    rw [e]; simp only [T64_eq]; omega
  have hl : ((2 ^ P.H - 1) * P.free.ones) &&& (g / T64) < P.free.md := lt_of_le_of_lt
    Nat.and_le_left (Box.ones_lt h' (lt_of_lt_of_le (Nat.sub_lt (pow_pos two_pos _) one_pos)
      (Nat.pow_le_pow_right two_pos (show P.H ≤ P.W by omega)))).2
  have h4 := IsMul.norm h' g
  refine ⟨by rw [e1]; omega, by rw [e1]; omega, by rw [e2]; omega, by rw [e2]; omega, ?_,
    h4.bound, h4.supp⟩
  have h5 : P.large (P.free.pol g) = ((((2 ^ P.H - 1) * P.free.ones) &&& (g / T64) : ℕ) : ℤ) -
      ((2 ^ (P.H - 1) * P.free.ones : ℕ) : ℤ) := Box.large_pol h' g
  rw [e1, h5, Nat.cast_add, Nat.cast_sub (hb.le.trans hle)]
  exact Int.modEq_iff_dvd.2 ⟨-1, by ring⟩

/-- A number for the box `P` stands for the same polynomial in the box `P.free`. -/
theorem IsNum.free (h : P.ok = true) {a : ℕ} {f : Pol2} (ha : IsNum P a f) :
    IsNum P.free a f where
  val := ha.val.of_dvd (Int.natCast_dvd_natCast.2 (Box.free_md_dvd h))
  bound := ha.bound
  supp := ha.supp

end QED.Algebra.RowCert

end
