/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Check
public import QED.DimReg.GaussProd

/-!
# Kernel checks of linear combinations: products

* `Prob.value_prod`: the value of a label is a product, if the lines of its sector fall into the
  lines of two sectors with independent loop momenta. The finite check is `prodOk`.
* `Prob.value_shift`: a sector may be moved to another place of the list of sectors, or to
  another problem.
-/

@[expose] public section

open QED.Algebra.CompactCert Matrix Set

namespace QED.DimReg.GaussCert

variable {P P₁ P₂ : Prob} {d t : ℝ}

/-! ### Moving a sector -/

/-- **The value of a label depends only on its sector.** The sector `k` of `P₁` is the sector
`k + c` of `P`. -/
theorem Prob.value_shift {κ c : ℕ} (hL : P.L = P₁.L) (h₀ : P.s₀ = P₁.s₀) (h₁ : P.s₁ = P₁.s₁)
    (hs : P.sec (κ / 16 ^ 9 + c) = P₁.sec (κ / 16 ^ 9))
    (h9 : (P₁.sec (κ / 16 ^ 9)).N + (P₁.sec (κ / 16 ^ 9)).M ≤ 9) :
    P.value d t (κ + c * 16 ^ 9) = P₁.value d t κ := by
  have hk : (κ + c * 16 ^ 9) / 16 ^ 9 = κ / 16 ^ 9 + c := Nat.add_mul_div_right _ _ (by positivity)
  have hdg (j : ℕ) (hj : j < 9) : dgt (κ + c * 16 ^ 9) j = dgt κ j := by
    obtain ⟨m, hm⟩ : ∃ m, 16 ^ 9 = 16 ^ j * (16 * m) :=
      ⟨16 ^ (8 - j), by rw [← pow_succ', ← pow_add]; congr 1; omega⟩
    rw [dgt, dgt, hm, show κ + c * (16 ^ j * (16 * m)) = κ + 16 ^ j * (16 * (c * m)) by ring,
      Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  rw [P.value_eq hk, P₁.value_eq rfl]
  have hsq : P.sq t = P₁.sq t := by rw [Prob.sq, Prob.sq, h₀, h₁]
  have key (S : Sec) (L : ℕ) (hS : S = P₁.sec (κ / 16 ^ 9)) (hL : L = P₁.L) :
      (S.form L t).val S.lines d (P₁.sq t) (idx _ (κ + c * 16 ^ 9)) =
        P₁.val d t (κ / 16 ^ 9) (idx _ κ) := by
    subst hS hL
    rw [Prob.val]
    congr 1
    funext j
    rw [idx, idx, hdg j (j.2.trans_le h9)]
  rw [Prob.val, hsq]
  exact key _ _ hs hL

/-! ### Products -/

/-- The variable `w` of the product is the variable `u` of the factor, whose loop momenta have the
numbers `o`, `o + 1`, ...; the factor has `m` loop momenta and the product has `L`. -/
def varOk (L o m : ℕ) (w u : Var) : Bool :=
  decide (w.a = u.a) && (decide (w.b = u.b) &&
    ((List.range (L + 1)).all fun i => (List.range (L + 1)).all fun j =>
      decide (w.mat i j = if (o ≤ i ∧ i < o + m ∨ i = L) ∧ (o ≤ j ∧ j < o + m ∨ j = L) then
        u.mat (if i = L then m else i - o) (if j = L then m else j - o) else 0)))

/-- The finite check of a product of the labels `κ₁` and `κ₂`. -/
def prodOk (P P₁ P₂ : Prob) (κ κ₁ κ₂ : ℕ) : Bool :=
  let S := P.sec (κ / 16 ^ 9)
  let S₁ := P₁.sec (κ₁ / 16 ^ 9)
  let S₂ := P₂.sec (κ₂ / 16 ^ 9)
  decide (P.L = P₁.L + P₂.L) && (decide (S.M = 0) && (decide (S₁.M = 0) && (decide (S₂.M = 0) &&
    (decide (S.N = S₁.N + S₂.N) &&
    (((List.range S₁.N).all fun h => varOk P.L 0 P₁.L (S.var h) (S₁.var h) &&
      decide (dgt κ h = dgt κ₁ h)) &&
    ((List.range S₂.N).all fun h => varOk P.L P₁.L P₂.L (S.var (S₁.N + h)) (S₂.var h) &&
      decide (dgt κ (S₁.N + h) = dgt κ₂ h)))))))

theorem mat_of_varOk {L o m : ℕ} {w u : Var} (h : varOk L o m w u = true) {i j : ℕ} (hi : i ≤ L)
    (hj : j ≤ L) : w.mat i j =
      if (o ≤ i ∧ i < o + m ∨ i = L) ∧ (o ≤ j ∧ j < o + m ∨ j = L) then
        u.mat (if i = L then m else i - o) (if j = L then m else j - o) else 0 := by
  simp only [varOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact h.2.2 i (by omega) j (by omega)

/-- **The value of a product.** -/
theorem Prob.value_prod {κ κ₁ κ₂ : ℕ} (h : prodOk P P₁ P₂ κ κ₁ κ₂ = true)
    (hF₁ : P₁.Fine d t (κ₁ / 16 ^ 9)) (hF₂ : P₂.Fine d t (κ₂ / 16 ^ 9)) (h₁ : P₁.sq t = P.sq t)
    (h₂ : P₂.sq t = P.sq t) : P.value d t κ = P₁.value d t κ₁ * P₂.value d t κ₂ := by
  simp only [prodOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hL, hM, hM₁, hM₂, hN, hl, hr⟩ := h
  set S := P.sec (κ / 16 ^ 9) with hS
  set S₁ := P₁.sec (κ₁ / 16 ^ 9) with hS₁
  set S₂ := P₂.sec (κ₂ / 16 ^ 9) with hS₂
  let a : Fin P₁.L ⊕ Fin P₂.L ≃ Fin P.L := finSumFinEquiv.trans (finCongr hL.symm)
  let b : Fin (S₁.N + S₁.M) ⊕ Fin (S₂.N + S₂.M) ↪ Fin (S.N + S.M) :=
    ((Equiv.sumCongr (finCongr (by omega)) (finCongr (by omega))).trans
      ((finSumFinEquiv (m := S₁.N) (n := S₂.N)).trans (finCongr (by omega)))).toEmbedding
  let c : Fin S₁.N ⊕ Fin S₂.N ≃ Fin S.N := finSumFinEquiv.trans (finCongr hN.symm)
  have hbl (h) : ((b (.inl h) : Fin _) : ℕ) = h := rfl
  have hbr (h) : ((b (.inr h) : Fin _) : ℕ) = S₁.N + h := rfl
  have hal (i) : ((a (.inl i) : Fin _) : ℕ) = i := rfl
  have har (i) : ((a (.inr i) : Fin _) : ℕ) = P₁.L + i := rfl
  have vl (h : Fin (S₁.N + S₁.M)) := (hl h (by have := h.2; omega)).1
  have vr (h : Fin (S₂.N + S₂.M)) := (hr h (by have := h.2; omega)).1
  have ml {w u : Var} (h : varOk P.L 0 P₁.L w u = true) : w.a = u.a ∧ w.b = u.b := by
    simp only [varOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  have mr {w u : Var} (h : varOk P.L P₁.L P₂.L w u = true) : w.a = u.a ∧ w.b = u.b := by
    simp only [varOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1⟩
  have hlast : ((Fin.last P.L : Fin _) : ℕ) = P.L := rfl
  have il (i : Fin P₁.L) : (i : ℕ) < P.L := by have := i.2; omega
  have ir (i : Fin P₂.L) : P₁.L + (i : ℕ) < P.L := by have := i.2; omega
  have Sp : GaussForm.Splits (S.form P.L t) (S₁.form P₁.L t) (S₂.form P₂.L t) a b := by
    constructor
    · intro h
      rw [Sec.form_m, Sec.form_m, hbl, (ml (vl h)).1, (ml (vl h)).2]
    · intro h
      rw [Sec.form_m, Sec.form_m, hbr, (mr (vr h)).1, (mr (vr h)).2]
    · intro h i j
      have hi := il i
      have hj := il j
      rw [Sec.form_apply, Sec.form_apply, hbl, mat_of_varOk (vl h) (Fin.is_le _) (Fin.is_le _)]
      simp only [Fin.val_castSucc, hal, hi.ne, hj.ne, ite_false, Nat.sub_zero, or_false,
        Nat.zero_le, zero_add, i.2, j.2, and_self, ite_true]
    · intro h i j
      have hi := ir i
      have hj := ir j
      rw [Sec.form_apply, Sec.form_apply, hbr, mat_of_varOk (vr h) (Fin.is_le _) (Fin.is_le _)]
      simp only [Fin.val_castSucc, har, hi.ne, hj.ne, ite_false, Nat.add_sub_cancel_left, or_false,
        Nat.le_add_right, Nat.add_lt_add_iff_left, i.2, j.2, and_self, ite_true]
    · intro h i
      have hi := il i
      rw [Sec.form_apply, Sec.form_apply, hbl, mat_of_varOk (vl h) (Fin.is_le _) (Fin.is_le _)]
      simp only [Fin.val_castSucc, hal, hi.ne, ite_false, Nat.sub_zero, or_false, hlast, or_true,
        Nat.zero_le, true_and, zero_add, i.2, and_self, ite_true, Fin.val_last]
    · intro h i
      have hi := ir i
      rw [Sec.form_apply, Sec.form_apply, hbr, mat_of_varOk (vr h) (Fin.is_le _) (Fin.is_le _)]
      simp only [Fin.val_castSucc, har, hi.ne, ite_false, Nat.add_sub_cancel_left, or_false,
        hlast, or_true, Nat.le_add_right, Nat.add_lt_add_iff_left, i.2, and_self,
        ite_true, Fin.val_last]
    · intro h
      rw [Sec.form_apply, Sec.form_apply, hbl, mat_of_varOk (vl h) (Fin.is_le _) (Fin.is_le _)]
      simp only [hlast, or_true, and_self, ite_true, Fin.val_last]
    · intro h
      rw [Sec.form_apply, Sec.form_apply, hbr, mat_of_varOk (vr h) (Fin.is_le _) (Fin.is_le _)]
      simp only [hlast, or_true, and_self, ite_true, Fin.val_last]
    · intro h i j
      have hi := ir i
      rw [Sec.form_apply, hbl, mat_of_varOk (vl h) (Fin.is_le _) (Fin.is_le _), ite_eq_right]
      · simp
      · simp only [Fin.val_castSucc, har]; omega
    · intro h i j
      have hi := il i
      have := i.2
      rw [Sec.form_apply, hbr, mat_of_varOk (vr h) (Fin.is_le _) (Fin.is_le _), ite_eq_right]
      · simp
      · simp only [Fin.val_castSucc, hal]; omega
    · intro h i j
      have hj := ir j
      rw [Sec.form_apply, hbl, mat_of_varOk (vl h) (Fin.is_le _) (Fin.is_le _), ite_eq_right]
      · simp
      · simp only [Fin.val_castSucc, har]; omega
    · intro h i j
      have hj := il j
      have := j.2
      rw [Sec.form_apply, hbr, mat_of_varOk (vr h) (Fin.is_le _) (Fin.is_le _), ite_eq_right]
      · simp
      · simp only [Fin.val_castSucc, hal]; omega
  have hall (x : Fin (S.N + S.M)) : x ∈ range S.lines :=
    mem_range_lines.2 (by have := x.2; omega)
  have hrb (x : Fin (S.N + S.M)) : x ∈ range b := by
    have hx := x.2
    by_cases h : (x : ℕ) < S₁.N
    · exact ⟨.inl ⟨x, by omega⟩, Fin.ext (hbl _)⟩
    · exact ⟨.inr ⟨x - S₁.N, by omega⟩, Fin.ext ((hbr _).trans (by simp only; omega))⟩
  have h1 := Sp.val_eq (g := S.lines) (g₁ := S₁.lines) (g₂ := S₂.lines) (c := c) (d := d)
    (s := P.sq t) (n := idx _ κ) (fun i => Fin.ext rfl) (fun i => Fin.ext rfl)
    (h₁ ▸ hF₁.1) (h₂ ▸ hF₂.1) (h₁ ▸ hF₁.2) (h₂ ▸ hF₂.2) (fun x hx => absurd (hall x) hx)
    fun x hx => absurd (hrb x) hx
  have e₁ : (fun h => idx (S.N + S.M) κ (b (.inl h))) = idx _ κ₁ := funext fun h => by
    rw [idx, idx, hbl, (hl h (by have := h.2; omega)).2]
  have e₂ : (fun h => idx (S.N + S.M) κ (b (.inr h))) = idx _ κ₂ := funext fun h => by
    rw [idx, idx, hbr, (hr h (by have := h.2; omega)).2]
  rw [e₁, e₂] at h1
  rw [Prob.value, Prob.value, Prob.value, Prob.val, Prob.val, Prob.val, h₁, h₂]
  exact h1

end QED.DimReg.GaussCert

end
