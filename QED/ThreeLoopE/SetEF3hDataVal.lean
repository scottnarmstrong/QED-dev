/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEThmRF3hSrc
public import QED.ThreeLoopE.SetEF3hNum
import all QED.ThreeLoopE.SetEF3hNum
import Mathlib.Tactic.Ring

/-!
# Values of the numerator expressions of f3h

`Ex.val` is the value of an expression and `exZ` a check, with packed polynomials, that it
vanishes. `val_yNum` gives the values of the numerators `yNum` in terms of `SetEF3hSharpDefs`.
-/

@[expose] public section

namespace QED.ThreeLoopE

open QED.Algebra.IBPCert SetEF3h SetEGauss QED.ChainProof.SetDModel

/-- The value of an expression. -/
def ThmR.Ex.val {K : Type*} [Ring K] (z : Fin 10 → K) : ThmR.Ex → K
  | .v i => z (Fin.ofNat 10 i)
  | .c n => n
  | .add a b => a.val z + b.val z
  | .mul a b => a.val z * b.val z

namespace SetEF3h.R

open ThmR ThmR.Ex

/-- The packed polynomial of an expression. -/
noncomputable def pk : Ex → Option DomPoly
  | .v i => bif Nat.blt i 10 then some [(domVar i, 1)] else none
  | .c n => some (eOne 0 n)
  | .add a b => oAdd (pk a) (pk b)
  | .mul a b => oMul (pk a) (pk b)

/-- The expression vanishes. -/
noncomputable def exZ (e : Ex) : Bool := (pk e).any List.isEmpty

theorem pk_rep (z : Fin 10 → ℂ) : ∀ e, ORep z (pk e) (e.val z)
  | .v i => by
    rintro p hp
    simp only [pk, Bool.cond_eq_ite, Option.ite_none_right_eq_some, Option.some.injEq,
      Nat.blt_eq] at hp
    obtain ⟨h, rfl⟩ := hp
    rw [hLit]
    interval_cases i <;> simp [Fin.prod_univ_succ, domVar, Ex.val]; rfl
  | .c n => by
    rintro p hp
    rw [← Option.some.inj hp, eVal_eOne, eMono_zero, map_mul, map_intCast, map_one, mul_one]; rfl
  | .add a b => (pk_rep z a).add (pk_rep z b)
  | .mul a b => (pk_rep z a).mul (pk_rep z b)

theorem exZ_val {e : Ex} (h : exZ e = true) (z : Fin 10 → ℂ) : e.val z = 0 := by
  obtain ⟨p, hp, h⟩ := Option.any_eq_true _ _ |>.1 h
  rw [← pk_rep z e p hp, List.isEmpty_iff.1 h, eVal_nil, map_zero]

/-! ### The numerators, with means defined by structural recursion -/

/-- `fhMomA` for the first index `0`; the kernel does not evaluate `xMomA`. -/
def yM0 : ℕ → ℕ → ℕ → Ex
  | 0, m, l => xGauss m l
  | j + 1, m, l => yM0 j (m + 1) l + (c 2 - c 2 * v 5) * yM0 j m (l + 1) +
      (c 2 * v 5 - v 5 * v 5) * yM0 j m l

/-- `fhMomA`. -/
def yMA (j : ℕ) : ℕ → ℕ → ℕ → Ex
  | 0, m, l => yM0 j m l
  | i + 1, m, l => yMA j i (m + 1) l - c 2 * v 5 * yMA j i m (l + 1) - v 5 * v 5 * yMA j i m l

/-- `fhMom`. -/
def yM (i j : ℕ) : Ex := yMA j i 0 0

/-- Twice `fhMomC`. -/
def yMC (δ : Ex) (i j : ℕ) : Ex :=
  (if 2 * i + j ≤ 2 then c 2 * yM i j else c 0) -
    (if 2 * i + j ≤ 1 then c 2 * δ * yM i (j + 1) else c 0) +
    if 2 * i + j = 0 then δ * δ * yM i (j + 2) else c 0

/-- A balanced sum, for short merges in the kernel. -/
def bal : ℕ → List Ex → Ex
  | 0, l => l.foldr (· + ·) (c 0)
  | n + 1, l => bal n (l.take (l.length / 2)) + bal n (l.drop (l.length / 2))

/-- `xNum` with these means. -/
def yNum (s t p q : Bool) : Ex :=
  match s, t with
  | true, true => if p && q then c 2 * bal 10 (fhTabN.map fun t => xEv false yM [t]) else c 0
  | false, true => c (-2) * (xUv .a p q yM + xD true q p yM)
  | true, false => c (-2) * (xUv .b p q yM + xD false p q yM)
  | false, false => c 2 * xUv .ab p q yM - xUv .one p q (yMC (v 6 + v 7)) +
      xUv .a p q (yMC (v 7)) + xUv .b p q (yMC (v 6)) - xUv .ab p q (yMC (c 0)) +
      xD false p q (yMC (v 6)) + xD true q p (yMC (v 7))

/-! ### Values -/

section Val

variable {K : Type*} [Field K] (z : Fin 10 → K)

@[simp] theorem val_v : (v 0).val z = z 0 ∧ (v 1).val z = z 1 ∧ (v 2).val z = z 2 ∧
    (v 3).val z = z 3 ∧ (v 4).val z = z 4 ∧ (v 5).val z = z 5 ∧ (v 6).val z = z 6 ∧
    (v 7).val z = z 7 ∧ (v 9).val z = z 9 := by repeat' constructor
@[simp] theorem val_c (n : ℤ) : (c n).val z = n := rfl
@[simp] theorem val_add (a b : Ex) : (a + b).val z = a.val z + b.val z := rfl
@[simp] theorem val_mul (a b : Ex) : (a * b).val z = a.val z * b.val z := rfl
@[simp] theorem val_sub (a b : Ex) : (a - b).val z = a.val z - b.val z := by
  change a.val z + ((-1 : ℤ) : K) * b.val z = _; push_cast; ring
@[simp] theorem val_pw (a : Ex) : ∀ n, (pw a n).val z = a.val z ^ n
  | 0 => by simp [pw]
  | 1 => by simp [pw]
  | n + 2 => by rw [pw, val_mul, val_pw a (n + 1), ← pow_succ']; simp

@[simp] theorem val_xPoly (p : QED.Algebra.IBPCert.Poly) :
    (xPoly p).val z = Poly.eval (z 9) p := by
  induction p with
  | nil => simp [xPoly]
  | cons a p ih => simp [xPoly, ih]

variable [CharZero K]

theorem val_xRis (a : Ex) (s : ℤ) : ∀ m, (xRis a s m).val z =
    2 ^ m * ∏ t ∈ Finset.range m, ((a.val z + s) / 2 + (t : K))
  | 0 => by simp [xRis]
  | m + 1 => by
    rw [xRis, Finset.prod_range_succ, val_mul, val_xRis a s m]; simp; ring

theorem val_yMA (j : ℕ) : ∀ i m l, (yMA j i m l).val z = fhMomA (z 9) (2 * z 4) (z 5) i j m l
  | 0, m, l => by
    rw [yMA]
    induction j generalizing m l with
    | zero =>
      rw [yM0, fhMomA, xGauss, fhGauss]
      generalize l / 2 = k
      split_ifs
      · simp [val_xRis, add_div, mul_pow, pow_add]; ring
      · simp
    | succ j ih => simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, yM0, fhMomA, ih]; ring
  | i + 1, m, l => by
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, yMA, fhMomA, val_yMA j i]; ring

/-- The means in the packed variables. -/
def zM : ℕ → ℕ → K := fhMom (z 9) (2 * z 4) (z 5)

/-- The block variables in the packed variables. -/
def zP : FHPt K := ⟨2 * z 0, z 1, 2 * z 2, z 3⟩

theorem val_yM : (fun i j => (yM i j).val z) = zM z := by
  funext i j; exact val_yMA z j i 0 0

theorem val_yMC (δ : Ex) :
    (fun i j => (yMC δ i j).val z) = fun i j => 2 * fhMomC (δ.val z) (zM z) i j := by
  funext i j
  have h (i j) : (yM i j).val z = zM z i j := val_yMA z j i 0 0
  unfold yMC fhMomC
  split_ifs <;> simp [h] <;> ring

omit [CharZero K] in
theorem fhEv_smul (d a : K) (v : FHPt K) (M : ℕ → ℕ → K) (l : LinComb) :
    fhEv d v (fun i j => a * M i j) l = a * fhEv d v M l := by
  unfold fhEv
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [LinComb.eval_cons, ih, fhMon]
    split <;> ring

omit [CharZero K] in
theorem val_xEv (s : Bool) (M : ℕ → ℕ → Ex) (l : LinComb) : (xEv s M l).val z =
    fhEv (z 9) (if s then (zP z).swap else zP z) (fun i j => (M i j).val z) l := by
  unfold fhEv
  induction l with
  | nil => simp [xEv]
  | cons t l ih =>
    obtain ⟨u, q⟩ := t
    rw [xEv, val_add, ih, LinComb.eval_cons]
    unfold fhMon
    dsimp only
    split
    · cases s <;> simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, bv, zP, FHPt.swap] <;> ring
    · simp

theorem val_xUv (S : FHUv) (p q : Bool) (M : ℕ → ℕ → Ex) : (xUv S p q M).val z =
    fhNumUv S p q (z 9) (zP z) fun i j => (M i j).val z := by
  cases S <;> cases p <;> cases q <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, xUv, fhNumUv,
      val_xEv, xF, xH, fhF, fhH, fhRho, bv, zP, FHPt.swap] <;> ring

theorem val_xD (s p q : Bool) (M : ℕ → ℕ → Ex) : (xD s p q M).val z =
    if p then fhNumD q (z 9) (if s then (zP z).swap else zP z) fun i j => (M i j).val z else 0 := by
  cases s <;> cases p <;> cases q <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, xD, fhNumD, fhG, fhOs,
      bv, zP, FHPt.swap] <;> ring

omit [CharZero K] in
theorem fhNumUv_smul (S : FHUv) (p q : Bool) (d a : K) (v : FHPt K) (M : ℕ → ℕ → K) :
    fhNumUv S p q d v (fun i j => a * M i j) = a * fhNumUv S p q d v M := by
  cases S <;> cases p <;> cases q <;> simp only [fhNumUv, fhEv_smul] <;> ring

omit [CharZero K] in
theorem fhNumD_smul (q : Bool) (d a : K) (v : FHPt K) (M : ℕ → ℕ → K) :
    fhNumD q d v (fun i j => a * M i j) = a * fhNumD q d v M := by
  simp only [fhNumD]; ring

omit [CharZero K] in
theorem val_bal : ∀ n l, (bal n l).val z = (l.map (Ex.val z)).sum
  | 0, l => by induction l with
    | nil => simp [bal]
    | cons a l ih => simpa [bal] using ih
  | n + 1, l => by
    rw [bal, val_add, val_bal n, val_bal n, ← List.sum_append, ← List.map_append,
      List.take_append_drop]

theorem val_one : (bal 10 (fhTabN.map fun t => xEv false yM [t])).val z =
    fhNumUv .one true true (z 9) (zP z) (zM z) := by
  rw [val_bal, List.map_map, fhNumUv]
  simp only [fhEv]
  induction fhTabN with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih, LinComb.eval_cons, Function.comp_apply, val_xEv, val_yM]
    simp [fhEv]

/-- **The values of the numerators.** -/
theorem val_yNum (s t p q : Bool) : (yNum s t p q).val z =
    let d := z 9
    let v := zP z
    let M := zM z
    let D := fun M => if p then fhNumD q d v M else 0
    let E := fun M => if q then fhNumD p d v.swap M else 0
    2 * match s, t with
    | true, true => fhNumUv .one p q d v M
    | false, true => -fhNumUv .a p q d v M - E M
    | true, false => -fhNumUv .b p q d v M - D M
    | false, false => fhNumUv .ab p q d v M - fhNumUv .one p q d v (fhMomC (z 6 + z 7) M) +
        fhNumUv .a p q d v (fhMomC (z 7) M) + fhNumUv .b p q d v (fhMomC (z 6) M) -
        fhNumUv .ab p q d v (fhMomC 0 M) + D (fhMomC (z 6) M) + E (fhMomC (z 7) M) := by
  rcases s with _ | _ <;> rcases t with _ | _
  on_goal 4 => cases p <;> cases q <;> simp [yNum, val_one, fhNumUv]
  all_goals simp only [yNum, val_add, val_sub, val_mul, val_c, val_xUv, val_xD,
    val_yM, val_yMC, fhNumUv_smul, fhNumD_smul, val_v, ite_true, Bool.false_eq_true, ite_false]
  all_goals push_cast; (try split_ifs) <;> ring

end Val

end SetEF3h.R

end QED.ThreeLoopE
