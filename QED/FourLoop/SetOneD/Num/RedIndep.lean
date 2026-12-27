/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedIndepTests
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The independence of the derivatives of the first component

`independent`: at `s = 1` the first 29 derivatives of the first component are linearly independent
as functions of the 29 components. The rows of the derivatives, times powers of the common
denominator, are polynomials with integer coefficients in `x = s - 1` (`rowP`). Their values at
`x = 0` form an integer matrix which has an inverse modulo 251, so its determinant is not zero.
-/

@[expose] public section

open Polynomial Filter Topology
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
namespace QED.FourLoop.QuenchedLoop.Num.Red.Indep
noncomputable section

/-! ### The polynomials of the lists -/

/-- The polynomial with the coefficients of a list, modulo 251. -/
def lz (l : List ℕ) : (ZMod 251)[X] := l.foldr (fun a P => C (a : ZMod 251) + X * P) 0

theorem lz_cons (a : ℕ) (l : List ℕ) : lz (a :: l) = C (a : ZMod 251) + X * lz l := rfl

theorem lz_hor (r c : ℕ) (l : List ℕ) :
    lz (hor r c l) = C (c : ZMod 251) + (X + C (r : ZMod 251)) * lz l := by
  induction l generalizing c with
  | nil =>
    change C ((c % 251 : ℕ) : ZMod 251) + X * 0 = C (c : ZMod 251) + _ * 0
    rw [ZMod.natCast_mod, mul_zero, mul_zero]
  | cons a l ih =>
    have h : hor r c (a :: l) = (c + r * a) % 251 :: hor r a l := rfl
    rw [h, lz_cons, lz_cons, ih, ZMod.natCast_mod]
    push_cast
    simp only [C_add, C_mul]
    ring

theorem intMod_cast (z : ℤ) : (intMod z : ZMod 251) = z := by
  have h : ((intMod z : ℕ) : ℤ) = z % 251 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  rw [← Int.cast_natCast, h]
  exact ZMod.intCast_mod z 251

/-- The polynomial in `x = s - 1` with integer coefficients which belongs to `gen`. -/
def genP (e : List ℕ) (k : ℕ) (l : List ℤ) : ℤ[X] :=
  (factors e).foldr (fun (r : ℕ) (P : ℤ[X]) => (X + C (r : ℤ)) * P)
    (l.foldr (fun (c : ℤ) (P : ℤ[X]) => C (k * c) + (X + 1) * P) 0)

/-- The reduction of an integer polynomial modulo 251. -/
def redZ : ℤ[X] →+* (ZMod 251)[X] := mapRingHom (Int.castRingHom (ZMod 251))

theorem lz_gen (e : List ℕ) (k : ℕ) (l : List ℤ) : lz (gen e k l) = redZ (genP e k l) := by
  rw [gen, genP]
  induction factors e with
  | nil =>
    simp only [List.foldr_nil]
    induction l with
    | nil => simp [lz]
    | cons c l ih =>
      rw [List.foldr_cons, List.foldr_cons, lz_hor, ih, intMod_cast]
      simp [redZ]
  | cons r e ih =>
    rw [List.foldr_cons, List.foldr_cons, lz_hor, ih]
    simp [redZ]

theorem lz_eqd {n : ℕ} : ∀ {l : List ℕ} {c : ℕ}, l.length ≤ n → eqd l c = true →
    red (cp n c) = lz l := by
  induction n with
  | zero =>
    intro l c h _
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h)
    simp [cp, lz]
  | succ n ih =>
    intro l c h h'
    rcases l with _ | ⟨a, l⟩
    · obtain rfl : c = 0 := Nat.eq_of_beq_eq_true h'
      rw [cp_zero]; simp [lz]
    · have h₁ : (Nat.beq a (c % 256) && eqd l (c / 256)) = true := h'
      rw [Bool.and_eq_true] at h₁
      rw [cp_succ, lz_cons, ← ih (Nat.le_of_succ_le_succ h) h₁.2, Nat.eq_of_beq_eq_true h₁.1]
      simp [red]

/-- The value of a polynomial in `x = s - 1`. -/
def at' (s : ℝ) : ℤ[X] →+* ℝ := (aeval (s - 1) : ℤ[X] →ₐ[ℤ] ℝ).toRingHom

theorem at_X (s : ℝ) : at' s X = s - 1 := aeval_X _

theorem at_C (s : ℝ) (c : ℤ) : at' s (C c) = c := by simp [at']

theorem at_gen (e : List ℕ) (k : ℕ) (l : List ℤ) (s : ℝ) : at' s (genP e k l) =
    k * ev l s * (s ^ (4 - e.getD 0 0) * (s + 1) ^ (4 - e.getD 1 0) * (s + 2) ^ (2 - e.getD 2 0) *
      (s + 4) ^ (4 - e.getD 3 0) * (s + 16) ^ (1 - e.getD 4 0)) := by
  have base (l : List ℤ) : at' s (l.foldr (fun (c : ℤ) (P : ℤ[X]) => C (k * c) + (X + 1) * P) 0) =
      k * ev l s := by
    induction l with
    | nil => simp [ev_nil]
    | cons c l ih =>
      rw [List.foldr_cons, map_add, at_C, map_mul, ih, map_add, at_X, map_one, ev_cons]
      push_cast; ring
  have rep (r m : ℕ) (P : ℤ[X]) : at' s ((List.replicate m r).foldr
      (fun (r : ℕ) (P : ℤ[X]) => (X + C (r : ℤ)) * P) P) = (s - 1 + r) ^ m * at' s P := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.foldr_cons, map_mul, ih, map_add, at_X, at_C]
      push_cast; ring
  rw [genP, factors, List.foldr_append, List.foldr_append, List.foldr_append, List.foldr_append,
    rep, rep, rep, rep, rep, base]
  push_cast
  rw [show s - 1 + 1 = s by ring, show s - 1 + 2 = s + 1 by ring, show s - 1 + 3 = s + 2 by ring,
    show s - 1 + 5 = s + 4 by ring, show s - 1 + 17 = s + 16 by ring]
  ring

/-! ### The rows of the derivatives -/

/-- The common denominator as a polynomial in `x = s - 1`. -/
def denP : ℤ[X] := genP [] 144 [1]

/-- The matrix of the limit system times the common denominator. -/
def matP (i j : Fin 29) : ℤ[X] := genP (aExp.getD i []) (con i) ((aNum.getD i []).getD j [])

theorem den_pos {s : ℝ} (hs : 0 < s) : 0 < at' s denP := by
  rw [denP, at_gen]
  simp only [ev_cons, ev_nil]
  norm_num
  positivity

/-- The matrix is that of the limit system. -/
theorem mat_eq {s : ℝ} (hs : 0 < s) (i j : Fin 29) :
    at' s (matP i j) = at' s denP * aMat s i j := by
  obtain ⟨h, h₀, h₁, h₂, h₃, h₄⟩ := con_test i i.2
  have h' : (aCon.getD i 0 : ℝ) * con i = 144 := by exact_mod_cast h
  have hd := aDen_ne i.2 hs
  have p₁ : 0 < s + 1 := by linarith
  have p₂ : 0 < s + 2 := by linarith
  have p₃ : 0 < s + 4 := by linarith
  have p₄ : 0 < s + 16 := by linarith
  rw [aMat, ← mul_div_assoc, eq_div_iff hd, matP, denP, at_gen, at_gen, aDen]
  simp only [ev_cons, ev_nil, List.getD_nil, Nat.sub_zero]
  have sp {x : ℝ} {a b : ℕ} (h : a ≤ b) : x ^ b = x ^ a * x ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [sp (x := s) h₀, sp (x := s + 1) h₁, sp (x := s + 2) h₂, sp (x := s + 4) h₃,
    sp (x := s + 16) h₄]
  push_cast
  rw [← h']
  ring

/-- **The rows of the derivatives**, times powers of the common denominator. -/
def rowP : ℕ → Fin 29 → ℤ[X]
  | 0 => Pi.single 0 1
  | k + 1 => fun j => denP * derivative (rowP k j) - k * derivative denP * rowP k j +
      ∑ i, rowP k i * matP i j

theorem hasDerivAt_at (P : ℤ[X]) (s : ℝ) :
    HasDerivAt (fun s => at' s P) (at' s (derivative P)) s := by
  have h := (P.hasDerivAt_aeval (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)
  rw [mul_one] at h
  exact h

theorem hasDerivAt_quot (P : ℤ[X]) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => at' s P / at' s denP ^ k)
      (at' s (denP * derivative P - k * derivative denP * P) / at' s denP ^ (k + 1)) s := by
  have h₀ := (den_pos hs).ne'
  have h := (hasDerivAt_at P s).fun_div ((hasDerivAt_at denP s).fun_pow k) (pow_ne_zero k h₀)
  refine h.congr_deriv ?_
  simp only [map_sub, map_mul, map_natCast]
  rcases k with _ | k
  · simp; field_simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

theorem chain_eq (k : ℕ) : ∀ s : ℝ, 0 < s → ∀ j, chain k s j =
    at' s (rowP k j) / at' s denP ^ k := by
  induction k with
  | zero =>
    intro s _ j
    change (Pi.single 0 1 : Fin 29 → ℝ) j = at' s ((Pi.single 0 1 : Fin 29 → ℤ[X]) j) / _
    rcases eq_or_ne j 0 with rfl | h
    · simp
    · simp [h]
  | succ k ih =>
    intro s hs j
    have h₀ := (den_pos hs).ne'
    have e : (fun s => chain k s j) =ᶠ[𝓝 s] fun s => at' s (rowP k j) / at' s denP ^ k := by
      filter_upwards [Ioi_mem_nhds hs] with t ht using ih t ht j
    change deriv (fun s => chain k s j) s + ∑ i, chain k s i * aMat s i j = _
    rw [e.deriv_eq, (hasDerivAt_quot _ k hs).deriv, rowP, map_add, add_div, map_sum,
      Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih s hs, map_mul, mat_eq hs, pow_succ]
    field_simp

/-- **The clause of the derivatives.** -/
theorem chain_deriv (k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (chain k) (fun j => chain (k + 1) s j - ∑ i, chain k s i * aMat s i j) s := by
  refine hasDerivAt_pi.mpr fun j => ?_
  have e : (fun s => chain k s j) =ᶠ[𝓝 s] fun s => at' s (rowP k j) / at' s denP ^ k := by
    filter_upwards [Ioi_mem_nhds hs] with t ht using chain_eq k t ht j
  have h := ((hasDerivAt_quot (rowP k j) k hs).congr_of_eventuallyEq e).differentiableAt.hasDerivAt
  refine h.congr_deriv ?_
  change _ = deriv (fun s => chain k s j) s + ∑ i, chain k s i * aMat s i j - _
  rw [add_sub_cancel_right]

/-! ### The rows modulo 251 -/

theorem den_rep : redZ denP = red (cp 17 eNum) := by
  rw [denP, ← lz_gen]; exact (lz_eqd den_test.1 den_test.2).symm

theorem genP_nil (e : List ℕ) (k : ℕ) : redZ (genP e k []) = 0 := by
  rw [genP]
  induction factors e with
  | nil => simp
  | cons r e ih => rw [List.foldr_cons, map_mul, ih, mul_zero]

theorem mat_rep (i j : Fin 29) :
    redZ (matP i j) = red (cp 17 ((tab.getD j []).getD i 0)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp table_test i (List.mem_range.mpr i.2)) j
    (List.mem_range.mpr j.2)
  simp only [tableTest, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [matP, List.isEmpty_iff.mp h₁, genP_nil, Nat.eq_of_beq_eq_true h₂, cp_zero, map_zero]
  · rw [matP, ← lz_gen]
    exact (lz_eqd (Nat.le_of_ble_eq_true h₁) h₂).symm

theorem first_row : ∀ j : Fin 29, (rows.getD 0 []).getD j 0 = if j = 0 then 1 else 0 := by
  decide +kernel

theorem row_rep : ∀ k < 29, ∀ j : Fin 29,
    Rep (29 - k) ((rows.getD k []).getD j 0) (redZ (rowP k j)) := by
  intro k
  induction k with
  | zero =>
    intro _ j
    have : redZ (rowP 0 j) - red (cp 29 ((rows.getD 0 []).getD j 0)) = 0 := by
      rw [first_row]
      change redZ ((Pi.single 0 1 : Fin 29 → ℤ[X]) j) - _ = 0
      rcases eq_or_ne j 0 with rfl | h
      · rw [ite_eq_left rfl, cp_one]; simp
      · rw [ite_eq_right h, cp_zero]; simp [h]
    rw [Rep, Nat.sub_zero, this]
    exact dvd_zero _
  | succ k ih =>
    intro hk j
    have h := List.all_eq_true.mp row_test k (List.mem_range.mpr (by omega))
    have e : 29 - k = 28 - k + 1 := by omega
    have := step_sound h den_rep mat_rep (P := fun j => redZ (rowP k j))
      (fun j => by rw [← e]; exact ih (by omega) j) j
    rw [show 29 - (k + 1) = 28 - k by omega, rowP]
    simp only [map_add, map_sub, map_mul, map_sum, map_natCast]
    have d : redZ (derivative (rowP k j)) = derivative (redZ (rowP k j)) :=
      (derivative_map _ _).symm
    have d' : redZ (derivative denP) = derivative (redZ denP) := (derivative_map _ _).symm
    rw [d, d']
    exact this

/-- The values of the rows at `s = 1`. -/
def valueMat : Matrix (Fin 29) (Fin 29) ℤ := Matrix.of fun k j => (rowP k j).coeff 0

theorem value_rep (k j : Fin 29) : (valueMat k j : ZMod 251) =
    (((rows.getD k []).getD j 0 % 256 : ℕ) : ZMod 251) := by
  have h := X_pow_dvd_iff.mp (row_rep k k.2 j) 0 (by omega)
  rw [coeff_sub, sub_eq_zero] at h
  have e : 29 - (k : ℕ) = 28 - k + 1 := by omega
  rw [e, cp_succ] at h
  simpa [redZ, red, valueMat] using h

theorem foldr_sum (f : ℕ → ℕ) (l : List ℕ) :
    l.foldr (fun j a => Nat.add (f j) a) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, List.map_cons, List.sum_cons]; rfl

theorem det_ne : valueMat.det ≠ 0 := by
  intro h
  set N : Matrix (Fin 29) (Fin 29) (ZMod 251) :=
    Matrix.of fun j l => (((inv.getD l []).getD j 0 : ℕ) : ZMod 251)
  have e : valueMat.map (Int.castRingHom (ZMod 251)) * N = 1 := by
    ext k l
    have h₁ := Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp inverse_test k
      (List.mem_range.mpr k.2)) l (List.mem_range.mpr l.2))
    have h₂ := congrArg (Nat.cast (R := ZMod 251)) h₁
    have h₃ : pair k l = ∑ j : Fin 29, (rows.getD k []).getD j 0 % 256 *
        (inv.getD l []).getD j 0 := by
      rw [pair, foldr_sum, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range,
        Finset.sum_range]
      rfl
    change ((pair k l % 251 : ℕ) : ZMod 251) = _ at h₂
    rw [ZMod.natCast_mod, h₃] at h₂
    push_cast at h₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.map_apply, eq_intCast, value_rep]
    refine Eq.trans ?_ (h₂.trans ?_)
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [N, Matrix.of_apply]
    · rcases eq_or_ne k l with rfl | hkl
      · simp
      · have : Nat.beq k l = false := by
          rw [← Bool.not_eq_true, Nat.beq_eq]; exact fun h => hkl (Fin.ext h)
        simp [this, hkl]
  have h₁ := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero,
    zero_mul] at h₁
  exact absurd h₁ (by decide)

end

end QED.FourLoop.QuenchedLoop.Num.Red.Indep

namespace QED.FourLoop.QuenchedLoop.Num.Red
open Indep

/-- **The first 29 derivatives of the first component are independent** at `s = 1`. -/
theorem independent (ρ : ℝ → ℝ) (z : ℝ) : (reduction ρ z).Independent := by
  refine ⟨one_pos, .of_forall fun _ => rfl, fun k _ => ?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds one_pos] with s hs using chain_deriv k hs
  · change LinearIndependent ℝ fun k : Fin 29 => chain k 1
    have h₀ := (den_pos one_pos).ne'
    have e (k : Fin 29) : chain k 1 = (Units.mk0 (at' 1 denP ^ (k : ℕ)) (pow_ne_zero _ h₀))⁻¹ •
        (valueMat.map (Int.castRingHom ℝ)) k := by
      funext j
      rw [chain_eq k 1 one_pos, Pi.smul_apply, Units.smul_def, Units.val_inv_eq_inv_val,
        Units.val_mk0, smul_eq_mul, div_eq_inv_mul]
      congr 1
      change aeval ((1 : ℝ) - 1) (rowP k j) = (((rowP k j).coeff 0 : ℤ) : ℝ)
      rw [sub_self, ← coeff_zero_eq_aeval_zero']
      simp
    simp only [e]
    refine LinearIndependent.units_smul ?_ _
    refine Matrix.linearIndependent_rows_of_det_ne_zero ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simpa using det_ne

end QED.FourLoop.QuenchedLoop.Num.Red
end
