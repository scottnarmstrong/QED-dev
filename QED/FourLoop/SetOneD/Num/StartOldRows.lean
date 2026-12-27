/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartTwo
public import QED.FourLoop.SetOneD.Num.RedOld
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The differential equations of the masters from the certificates

`masterEquations`: the differential equations `MasterEquations` of the 36 masters near `s = 0`. The
certificates give the derivatives as combinations with coefficients in `d` and `s`
(`oldRel_deriv`). The tables of the expansions use `ε = (4 - d) / 2`. `epsItems` writes a polynomial
in `s` and `ε`, times a power of two, as a list of multipliers in `d` and `s`, and the kernel
compares the two forms.
-/

@[expose] public section

open Filter Topology QED.DimReg.GaussCert
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num

open Red

/-! ### Polynomials in `ε` as polynomials in `d` -/

/-- The polynomial `2 ^ n` times `l` at `-t / 2`, as a polynomial in `t`. -/
def halfK : ℕ → ℤ → List ℤ → List (List ℤ)
  | _, _, [] => []
  | n, e, c :: l => [e * c * 2 ^ n] :: halfK (n - 1) (-e) l

theorem halfK_ok (t s : ℝ) : ∀ (l : List ℤ) (n : ℕ) (e : ℤ), l.length ≤ n + 1 →
    pv (halfK n e l) t s = e * 2 ^ n * ev l (-t / 2)
  | [], _, _, _ => by simp [halfK, pv_nil, ev_nil]
  | [c], n, e, _ => by simp [halfK, pv_cons, pv_nil, ev_cons, ev_nil]; ring
  | c :: c' :: l, n, e, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    have h1 := halfK_ok t s (c' :: l) n (-e) (by simpa using h)
    rw [halfK, pv_cons, Nat.add_sub_cancel, h1, ev_cons (c := c) (l := c' :: l)]
    generalize ev (c' :: l) (-t / 2) = y
    simp only [ev_cons, ev_nil]
    push_cast
    ring

/-- The multipliers for `c s ^ v` times a polynomial in `s` and `ε`, each with the row `E`. The
common factor is `2 ^ n`. -/
def epsItems (n : ℕ) (c : ℤ) (x : List ℕ) (E : Row) : ℕ → List (List ℤ) → List (Mt × Row)
  | _, [] => []
  | v, r :: l => (⟨c, [(0, v, 1)], halfK n 1 r, x⟩, E) :: epsItems n c x E (v + 1) l

/-- The value of a list of multipliers. -/
noncomputable def itemsVal (L : List (Mt × Row)) (d s : ℝ) (V : ℕ → ℝ) : ℝ :=
  (L.map fun i => i.1.val fac₂ d s * i.2.val d s V).sum

theorem itemsVal_append (L L' : List (Mt × Row)) (d s : ℝ) (V : ℕ → ℝ) :
    itemsVal (L ++ L') d s V = itemsVal L d s V + itemsVal L' d s V := by simp [itemsVal]

/-- The lengths of the coefficients are at most `n + 1`. -/
def shortK (n : ℕ) (p : List (List ℤ)) : Bool := p.all fun r => Nat.ble r.length (n + 1)

theorem epsItems_ok {n : ℕ} (c : ℤ) (x : List ℕ) (E : Row) (d s : ℝ) (V : ℕ → ℝ) :
    ∀ (p : List (List ℤ)) (v : ℕ), shortK n p = true → itemsVal (epsItems n c x E v p) d s V =
      2 ^ n * (s ^ v * pv p s (epsAt d)) * (c * mon fac₂ x (d - 4) s * E.val d s V)
  | [], _, _ => by simp [epsItems, itemsVal, pv_nil]
  | r :: p, v, h => by
    simp only [shortK, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h
    have h1 := epsItems_ok c x E d s V p (v + 1) h.2
    have h2 := halfK_ok (d - 4) s r n 1 h.1
    have h3 : -(d - 4) / 2 = epsAt d := by unfold epsAt; ring
    have h4 : itemsVal (epsItems n c x E v (r :: p)) d s V =
        (c * evL [(0, v, 1)] d s * pv (halfK n 1 r) (d - 4) s * mon fac₂ x (d - 4) s) *
          E.val d s V + itemsVal (epsItems n c x E (v + 1) p) d s V := rfl
    rw [h4, h1, h2, h3, pv_cons]
    simp only [evL_cons, evL_nil]
    push_cast
    ring

/-! ### The comparison -/

/-- The multipliers for the right side of an equation. -/
def sideItems (n : ℕ) (c : ℤ) (x : List ℕ) (L : List (ℕ × ℕ × List (List ℤ))) :
    List (Mt × Row) :=
  L.flatMap fun e => epsItems n c x [(masterKey e.1, [(0, 0, 1)])] e.2.1 e.2.2

theorem sideItems_ok {n : ℕ} (c : ℤ) (x : List ℕ) (d s : ℝ) :
    ∀ L : List (ℕ × ℕ × List (List ℤ)), (L.all fun e => shortK n e.2.2) = true →
      itemsVal (sideItems n c x L) d s (pval d s) =
        2 ^ n * masterSum L d s * (c * mon fac₂ x (d - 4) s)
  | [], _ => by simp [sideItems, itemsVal, masterSum]
  | e :: L, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 := sideItems_ok c x d s L h.2
    have h2 := epsItems_ok c x [(masterKey e.1, [(0, 0, 1)])] d s (pval d s) e.2.2 e.2.1 h.1
    have h3 : Row.val [(masterKey e.1, [(0, 0, 1)])] d s (pval d s) =
        (masterPoint e.1).val d s := by
      simp [Row.val, pval, masterPoint]
    have h4 : masterSum (e :: L) d s = s ^ e.2.1 * pv e.2.2 s (epsAt d) *
        (masterPoint e.1).val d s + masterSum L d s := rfl
    rw [sideItems, List.flatMap_cons, itemsVal_append, h2, ← sideItems, h1, h3, h4]
    ring

/-- The certificate of the derivative of the master of number `a`. -/
def oldRow (a : ℕ) : Rcomb := (oldRel.find? fun r => r.key == masterKey a).getD ⟨0, 0, [], []⟩

/-- **The check** that the equation of number `a` is the derivative in the certificate. -/
noncomputable def oldK (W D n : ℕ) (a : ℕ) : Bool :=
  let r := oldRow a
  let R := masterRow a
  (r.key == masterKey a && r.con != 0 && Nat.beq (r.x.getD 15 0) 0 && Nat.ble r.x.length 19) &&
    (shortK n R.q && R.all.all fun e => shortK n e.2.2) &&
      linK W D relTree fac₂ (epsItems n 1 [] r.E (R.w + 1) R.q ++ sideItems n (-r.con) r.x R.all)

theorem old_ok : ∀ a < 36, oldK 160 40 14 a = true := by decide +kernel

theorem oldRow_mem {a : ℕ} (h : (oldRow a).con ≠ 0) : oldRow a ∈ oldRel := by
  unfold oldRow at h ⊢
  cases h1 : oldRel.find? fun r => r.key == masterKey a with
  | none => rw [h1] at h; exact absurd rfl h
  | some r => exact List.mem_of_find?_eq_some h1

/-- **The differential equations of the masters**, for all `s > 0`. -/
theorem master_equation {a : ℕ} (ha : a < 36) {d s : ℝ} (hd : d ∈ Dims) (hs : 0 < s) :
    ∃ g, HasDerivAt ((masterPoint a).val d) g s ∧
      s ^ (masterRow a).w * pv (masterRow a).q s (epsAt d) * (s * g) =
        masterSum (masterRow a).all d s := by
  have h := old_ok a ha
  simp only [oldK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩, h7⟩ := h
  have h8 := oldRel_deriv hd hs _ (oldRow_mem h2)
  rw [h1] at h8
  refine ⟨_, h8, ?_⟩
  have h9 : itemsVal _ d s (pval d s) = 0 := linK_ok h7 d s (pval d s)
  rw [itemsVal_append, epsItems_ok 1 [] _ d s _ _ _ h5, sideItems_ok _ _ d s _ h6, mon_nil] at h9
  have hx : mon fac₂ (oldRow a).x (d - 4) s ≠ 0 := mon_ne_of fun i hi h0 =>
    fac₂_ne hd hs i hi fun h15 => h0 (h15 ▸ h3)
  have hc : ((oldRow a).con : ℝ) ≠ 0 := by exact_mod_cast h2
  have h2n : (2 : ℝ) ^ 14 ≠ 0 := by norm_num
  push_cast at h9
  field_simp
  refine mul_left_cancel₀ h2n ?_
  linear_combination h9

/-- **The differential equations of the masters.** -/
theorem masterEquations : MasterEquations := by
  filter_upwards [toFour_dims] with d hd a ha
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact master_equation ha hd hs

end QED.FourLoop.QuenchedLoop.Num

end
