/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.TraceLabels.Join

/-! # From the last register of a run to the term of its diagram

A record of the last register has the key `k` with 14 fields of 5 bits: the field `i` is the
exponent of the inverse of the label `i`.

* `keyMonomial`: the monomial of a key; `keySum`: the value of the records;
* `term_of_keys`: **the value of the last register, times the monomial of the photons and of the
  lines, is a rational number times the labels of the term**, in the form that `RunHasValue` has for
  the runs of set 3. -/

@[expose] public section

open Finset QED.DimReg QED.DimReg.FormalTrace QED.DimReg.GaussCert
open QED.FourLoop.LineTrace hiding Point
open QED.FourLoop.LineTrace (Point)
open QED.FourLoop.GroupV QED.FourLoop.GroupV.TraceLabels
open QED.FourLoop.GroupV.Word hiding Point

namespace QED.FourLoop.GroupV.TraceLabels.LastRegister
noncomputable section

/-- The place of the exponent `i` in a key of the last layout. -/
def place (i : ℕ) : ℕ := if i < 8 then 5 * i else 3 + 5 * i
/-- The exponent `i` of a key. -/
def expo (k i : ℕ) : ℕ := k / 2 ^ place i % 32
/-- The monomial of a key: each label has the exponent `-expo k i`. -/
def keyMonomial (k : ℕ) : HostLabelsˣ := (monomial (expo k))⁻¹
/-- **The value of the records** with the keys `s` and the coefficients `c`. -/
def keySum (s : Finset ℕ) (c : ℕ → HostLabels) : HostLabels := ∑ k ∈ s, c k *
    (keyMonomial k : HostLabels)

theorem monomial_eq (b : ℕ → ℕ) : monomial b = ∏ i ∈ range 14, zVar labelCount i ^ b i := rfl

/-- Twice a variable of the run is the inverse of a label. -/
theorem twice_unit (i : ℕ) : two labelCount * runUnits (i + 1) = (zVar labelCount i)⁻¹ := by
  rw [show runUnits (i + 1) = (two labelCount)⁻¹ * (zVar labelCount (i + 1 - 1))⁻¹ from rfl,
      mul_inv_cancel_left, Nat.add_sub_cancel]

theorem keyMonomial_eq (k : ℕ) :
    (∏ i ∈ range 14, ((two labelCount * runUnits (i + 1) : HostLabelsˣ) : HostLabels) ^
        (k / 2 ^ place i % 32)) = keyMonomial k := by
  rw [keyMonomial, monomial_eq, ← prod_inv_distrib, Units.coe_prod]
  exact prod_congr rfl fun i _ => by rw [twice_unit, ← Units.val_pow_eq_pow_val, inv_pow]; rfl

theorem monomial_cons {j : ℕ} (hj : j < 14) (l : List ℕ) :
    monomial (fun i => (j :: l).count i) = zVar labelCount j * monomial fun i => l.count i := by
  have h1 : (fun i => (j :: l).count i) = fun i => (if j = i then 1 else 0) + l.count i :=
    funext fun i => by simp [List.count_cons, add_comm]
  have h2 : monomial (fun i => if j = i then 1 else 0) = zVar labelCount j := by
    rw [monomial_eq, prod_eq_single_of_mem j (mem_range.2 hj) fun i _ hi => by
      rw [ite_eq_right (Ne.symm hi), pow_zero],
      ite_eq_left rfl, pow_one]
  rw [h1, monomial_add, h2]

theorem lines_eq {ls : List ℕ} (h : ∀ j ∈ ls, j < 14) :
    (ls.map fun l => two labelCount * runUnits (l + 1)).prod⁻¹ = monomial fun i => ls.count i := by
  induction ls with
  | nil => simp [monomial]
  | cons j l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.prod_cons, mul_inv, ih h.2, twice_unit, inv_inv, monomial_cons h.1]

variable {mask : Fin 7 → Finset Photon} {D : Fin 5 → Fin 5 → MvPolynomial (Fin (4 + 7 + 3)) ℝ}
    {G : Gram}
  {num : List (ℕ × ℤ) → ℕ} {d : ℝ}

private theorem factor_one {A B o : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (ho : o ≠ 0) :
    A * 2 ^ 6 / (4 * B * o) * (1 / A) * (o * (4 * B * (1 / 2) ^ 6)) = 1 := by
  field_simp

/-- **The term of a diagram from the last register of its run.** The run gives `m₁` times the
reading, the term has the weight `o * m₁`. -/
theorem term_of_keys (hm : Matches mask D (dataAt (scalar d) runUnits G) num d)
    (hi : Function.Injective mask) {m m₁ o : ℤ}
    (ho : o ≠ 0) (hm₁ : m = o * m₁) {w : List Photon} {a n : ℕ} {v₀ : List (Word.Point 4)}
        (hx : FactorFits mask (.vertex true w a 0 0) n v₀) {v : List Point}
    (hl : linesOf m (.vertex true w a 0 0) = [(m, v)]) {num' : List (ℕ × ℤ) → ℕ}
        (hn : agree num' num v = true)
    {ph base ls : List ℕ} (hb : monoOk v₀ ph (base ++ ls) = true) {s : Finset ℕ}
        {c : ℕ → HostLabels}
    (h : (m₁ : HostLabels) * reading (dataAt (scalar d) runUnits G) num' v =
      4 * (base.map (dataAt (scalar d) runUnits G).inv).prod *
        ∑ k ∈ s, c k * ((∏ i ∈ range 14,
            ((two labelCount * runUnits (i + 1) : HostLabelsˣ) : HostLabels) ^
          (k / 2 ^ place i % 32)) * (((ls.map fun l => two labelCount * runUnits (l + 1)).prod⁻¹ :
              HostLabelsˣ) : HostLabels) *
          (((two labelCount)⁻¹ : HostLabelsˣ) : HostLabels) ^ 6)) :
    (monomial (baseExponents ph (base ++ ls)) : HostLabels) * keySum s c =
      ((2 ^ (n + 2) * 2 ^ 6 / (4 * 2 ^ base.length * o) : ℚ) : ℝ) • termLabels mask D d
          (bare m w a) := by
  simp only [monoOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
  have h1 : termLabels mask D d (bare m w a) = ((1 / 2 : ℝ) ^ (n + 2)) •
      (photonMonomial (q := 7) 3 v₀ *
      ((m : HostLabels) * reading (dataAt (scalar d) runUnits G) num' v)) := by
    have := terms_of_run hm hi (ks := [(m, w, a)]) (n := n) (v₀ := v₀) (by simpa using hx) (l :=
        [(m, v)]) (by simp [hl])
      (num' := num') (by simpa using hn)
    simpa using this
  have h2 : monomial (baseExponents ph (base ++ ls)) = monomial (fun i => if i ∈ ph then 1 else 0) *
      ((monomial fun i => base.count i) * monomial fun i => ls.count i) := by
    rw [← monomial_add, ← monomial_add]
    exact congrArg monomial (funext fun i => by rw [baseExponents, List.count_append])
  have h3 : (((two labelCount)⁻¹ : HostLabelsˣ) : HostLabels) ^ 6 = scalar ((1 / 2) ^ 6) := by
    have h4 : (((two labelCount)⁻¹ : HostLabelsˣ) : HostLabels) = scalar (1 / 2) := by
      rw [one_div]; rfl
    rw [h4, ← map_pow]
  have h5 : ∑ k ∈ s, c k * ((∏ i ∈ range 14,
      ((two labelCount * runUnits (i + 1) : HostLabelsˣ) : HostLabels) ^
        (k / 2 ^ place i % 32)) * (((ls.map fun l => two labelCount * runUnits (l + 1)).prod⁻¹ :
            HostLabelsˣ) : HostLabels) *
        (((two labelCount)⁻¹ : HostLabelsˣ) : HostLabels) ^ 6) =
      scalar ((1 / 2) ^ 6) * ((monomial fun i => ls.count i : HostLabelsˣ) * keySum s c) := by
    rw [keySum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [keyMonomial_eq, lines_eq fun j hj => hb3 j (List.mem_append_right _ hj), h3]
    ring
  have h6 : (2 : HostLabels) ^ base.length = scalar (2 ^ base.length) := by
    rw [scalar, map_pow, map_ofNat]
  have h7 : (4 : HostLabels) = scalar 4 := by rw [scalar, map_ofNat]
  have h8 : ((m : ℤ) : HostLabels) * reading (dataAt (scalar d) runUnits G) num' v = scalar o *
      ((m₁ : HostLabels) *
      reading (dataAt (scalar d) runUnits G) num' v) := by
    rw [hm₁, Int.cast_mul, mul_assoc, ← map_intCast (algebraMap ℝ HostLabels) o]
  rw [h1, h8, h, h5, photonMonomial_eq v₀ ph hb1 hb2, inv_prod_eq _ _ fun j hj =>
      hb3 j (List.mem_append_left _ hj), h2, h6, h7,
    smul_smul, Algebra.smul_def, Units.val_mul, Units.val_mul]
  have h9 : algebraMap ℝ HostLabels (((2 ^ (n + 2) * 2 ^ 6 / (4 * 2 ^ base.length * o) : ℚ) : ℝ) *
      (1 / 2) ^ (n + 2)) *
      (scalar o * (scalar 4 * scalar (2 ^ base.length) * scalar ((1 / 2) ^ 6))) = 1 := by
    rw [scalar, scalar, scalar, scalar, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        ← map_one (algebraMap ℝ HostLabels)]
    congr 1
    push_cast
    rw [one_div_pow]
    exact factor_one (by positivity) (by positivity) (Int.cast_ne_zero.mpr ho)
  generalize algebraMap ℝ HostLabels _ = q at h9 ⊢
  linear_combination (-(monomial (fun i => if i ∈ ph then 1 else 0) : HostLabels) *
      (monomial fun i => base.count i : HostLabelsˣ) *
    (monomial fun i => ls.count i : HostLabelsˣ) * keySum s c) * h9
end
end QED.FourLoop.GroupV.TraceLabels.LastRegister
