/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetDDomPolySound
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial identities over the reals checked by the kernel

* `polyEv p v`: the value of a packed polynomial at a real point;
* `CertExpr`: polynomial expressions with packed polynomials as leaves, their value `CertExpr.ev`
  and their packed form `CertExpr.run`;
* `CertExpr.ev_eq_zero`: an expression whose packed form is empty vanishes at every point;
* `polyDer`, `hasDerivAt_polyEv`: the partial derivatives of a packed polynomial.
-/

@[expose] public section

open QED.ChainProof.SetDModel
open QED.Algebra.IBPCert (intIsZero eq_zero_of_intIsZero)

namespace QED.TotalProof.Lbl

/-- The value of a packed polynomial at a real point. -/
noncomputable def polyEv (p : DomPoly) (v : Fin 11 → ℝ) : ℝ :=
  MvPolynomial.aeval v (domToPoly p)

/-- The value of a packed monomial at a real point. -/
noncomputable def monoEv (m : ℕ) (v : Fin 11 → ℝ) : ℝ := ∏ k : Fin 11, v k ^ domDigit k m

theorem aeval_domMono (m : ℕ) (v : Fin 11 → ℝ) :
    MvPolynomial.aeval v (domMono m) = monoEv m v := by
  simp [domMono, monoEv, map_prod]

theorem polyEv_nil (v : Fin 11 → ℝ) : polyEv [] v = 0 := by simp [polyEv]

theorem polyEv_cons (s : ℕ × ℤ) (p : DomPoly) (v : Fin 11 → ℝ) :
    polyEv (s :: p) v = s.2 * monoEv s.1 v + polyEv p v := by
  simp [polyEv, aeval_domMono]

theorem polyEv_add (p q : DomPoly) (v : Fin 11 → ℝ) :
    polyEv (domAdd p q) v = polyEv p v + polyEv q v := by
  simp [polyEv, domToPoly_add]

theorem polyEv_mul {p q : DomPoly} (hp : domValid p = true) (hq : domValid q = true)
    (v : Fin 11 → ℝ) : polyEv (domMul p q) v = polyEv p v * polyEv q v := by
  simp [polyEv, domToPoly_mul hp hq]

theorem polyEv_sum (n : ℕ) (l : List DomPoly) (v : Fin 11 → ℝ) :
    polyEv (domSum n l) v = (l.map fun p => polyEv p v).sum := by
  rw [polyEv, domToPoly_sum, map_list_sum, List.map_map]; rfl

/-! ### Expressions -/

/-- Polynomial expressions with packed polynomials as leaves. -/
inductive CertExpr where
  | var (k : ℕ)
  | int (z : ℤ)
  | data (p : DomPoly)
  | add (a b : CertExpr)
  | mul (a b : CertExpr)
  | pow (a : CertExpr) (n : ℕ)

namespace CertExpr

instance : Add CertExpr := ⟨add⟩
instance : Mul CertExpr := ⟨mul⟩
instance : Neg CertExpr := ⟨fun a => mul (int (-1)) a⟩
instance : Sub CertExpr := ⟨fun a b => add a (mul (int (-1)) b)⟩
instance : NatPow CertExpr := ⟨pow⟩
instance (n : ℕ) : OfNat CertExpr n := ⟨int n⟩

/-- The value at a real point. -/
noncomputable def ev (v : Fin 11 → ℝ) : CertExpr → ℝ
  | var k => if h : k < 11 then v ⟨k, h⟩ else 0
  | int z => z
  | data p => polyEv p v
  | add a b => ev v a + ev v b
  | mul a b => ev v a * ev v b
  | pow a n => ev v a ^ n

@[simp] theorem ev_add' (v : Fin 11 → ℝ) (a b : CertExpr) : ev v (a + b) = ev v a + ev v b := rfl
@[simp] theorem ev_mul' (v : Fin 11 → ℝ) (a b : CertExpr) : ev v (a * b) = ev v a * ev v b := rfl
@[simp] theorem ev_pow' (v : Fin 11 → ℝ) (a : CertExpr) (n : ℕ) : ev v (a ^ n) = ev v a ^ n := rfl
@[simp] theorem ev_ofNat (v : Fin 11 → ℝ) (n : ℕ) : ev v (OfNat.ofNat n) = n := by
  change ((n : ℤ) : ℝ) = n; simp
@[simp] theorem ev_neg' (v : Fin 11 → ℝ) (a : CertExpr) : ev v (-a) = -ev v a := by
  change ((-1 : ℤ) : ℝ) * ev v a = -ev v a; simp
@[simp] theorem ev_sub' (v : Fin 11 → ℝ) (a b : CertExpr) : ev v (a - b) = ev v a - ev v b := by
  change ev v a + ((-1 : ℤ) : ℝ) * ev v b = _; simp [sub_eq_add_neg]
@[simp] theorem ev_data (v : Fin 11 → ℝ) (p : DomPoly) : ev v (data p) = polyEv p v := rfl
@[simp] theorem ev_int (v : Fin 11 → ℝ) (z : ℤ) : ev v (int z) = z := rfl

/-- The packed form; `none` when a digit becomes too large. -/
def run : CertExpr → Option DomPoly
  | var k => bif Nat.blt k 11 then some [(domVar k, 1)] else none
  | int z => bif intIsZero z then some [] else some [(0, z)]
  | data p => some p
  | add a b => match run a, run b with
    | some p, some q => some (domAdd p q)
    | _, _ => none
  | mul a b => match run a, run b with
    | some p, some q => domMulO p q
    | _, _ => none
  | pow a n => match run a with
    | some p => domPowO p n [(0, 1)]
    | none => none

theorem polyEv_one (v : Fin 11 → ℝ) (z : ℤ) : polyEv [(0, z)] v = z := by
  have h : monoEv 0 v = 1 := by simp [monoEv, domDigit_eq]
  simp [polyEv_cons, polyEv_nil, h]

theorem polyEv_mulO {p q r : DomPoly} (h : domMulO p q = some r) (v : Fin 11 → ℝ) :
    polyEv r v = polyEv p v * polyEv q v := by
  rw [domMulO] at h
  cases hp : domValid p <;> cases hq : domValid q <;> simp [hp, hq] at h
  rw [← h, polyEv_mul hp hq]

theorem polyEv_powO (p : DomPoly) (v : Fin 11 → ℝ) : ∀ (n : ℕ) (q r : DomPoly),
    domPowO p n q = some r → polyEv r v = polyEv p v ^ n * polyEv q v
  | 0, q, r, h => by
    simp only [domPowO, Option.some.injEq] at h
    simp [h]
  | n + 1, q, r, h => by
    rw [domPowO] at h
    split at h
    · simp at h
    · rename_i s hs
      rw [polyEv_mulO h, polyEv_powO p v n q s hs, pow_succ]
      ring

theorem ev_run (v : Fin 11 → ℝ) : ∀ (e : CertExpr) (p : DomPoly),
    run e = some p → polyEv p v = ev v e
  | var k, p, h => by
    rw [run] at h
    cases hk : Nat.blt k 11 with
    | false => simp [hk] at h
    | true =>
      have hk' : k < 11 := Nat.blt_eq.mp hk
      simp only [hk, Bool.cond_true, Option.some.injEq] at h
      rw [← h, ev, dite_eq_left hk', polyEv_cons, polyEv_nil, ← aeval_domMono,
        domMono_var ⟨k, hk'⟩]
      simp
  | int z, p, h => by
    rw [run] at h
    cases hz : intIsZero z with
    | false =>
      simp only [hz, Bool.cond_false, Option.some.injEq] at h
      rw [← h, polyEv_one, ev]
    | true =>
      simp only [hz, Bool.cond_true, Option.some.injEq] at h
      have h0 : z = 0 := eq_zero_of_intIsZero hz
      rw [← h, polyEv_nil, ev, h0, Int.cast_zero]
  | data q, p, h => by
    simp only [run, Option.some.injEq] at h
    rw [h, ev]
  | add a b, p, h => by
    rw [run] at h
    split at h
    · rename_i q r hq hr
      simp only [Option.some.injEq] at h
      rw [← h, polyEv_add, ev_run v a q hq, ev_run v b r hr, ev]
    · simp at h
  | mul a b, p, h => by
    rw [run] at h
    split at h
    · rename_i q r hq hr
      rw [polyEv_mulO h, ev_run v a q hq, ev_run v b r hr, ev]
    · simp at h
  | pow a n, p, h => by
    rw [run] at h
    split at h
    · rename_i q hq
      rw [polyEv_powO q v n _ _ h, ev_run v a q hq, polyEv_one, ev]
      simp
    · simp at h

/-- The test for the zero polynomial. -/
def isZero (e : CertExpr) : Bool := match run e with
  | some [] => true
  | _ => false

theorem ev_eq_zero {e : CertExpr} (h : isZero e = true) (v : Fin 11 → ℝ) : ev v e = 0 := by
  rw [isZero] at h
  split at h
  · rename_i h1
    rw [← ev_run v e [] h1, polyEv_nil]
  · simp at h

end CertExpr

/-! ### Substitution and extraction -/

namespace CertExpr

/-- The product of the powers of `σ 0, …, σ (n - 1)` with the digits of `m` as exponents. -/
def monoSub (σ : ℕ → CertExpr) (m : ℕ) : ℕ → CertExpr
  | 0 => 1
  | n + 1 => bif Nat.beq (domDigit n m) 0 then monoSub σ m n
    else mul (pow (σ n) (domDigit n m)) (monoSub σ m n)

/-- Substitution of expressions for the variables of a packed polynomial. -/
def subst (σ : ℕ → CertExpr) : DomPoly → CertExpr
  | [] => 0
  | s :: p => add (mul (int s.2) (monoSub σ s.1 11)) (subst σ p)

theorem ev_monoSub (σ : ℕ → CertExpr) (m : ℕ) (v : Fin 11 → ℝ) : ∀ n : ℕ,
    ev v (monoSub σ m n) = ∏ k ∈ Finset.range n, ev v (σ k) ^ domDigit k m
  | 0 => by
    change ((1 : ℤ) : ℝ) = _
    simp
  | n + 1 => by
    rw [monoSub, Finset.prod_range_succ]
    cases h : Nat.beq (domDigit n m) 0 with
    | true => rw [Bool.cond_true, ev_monoSub σ m v n, Nat.eq_of_beq_eq_true h, pow_zero, mul_one]
    | false => rw [Bool.cond_false, ev, ev, ev_monoSub σ m v n, mul_comm]

theorem ev_subst (σ : ℕ → CertExpr) (v : Fin 11 → ℝ) : ∀ p : DomPoly,
    ev v (subst σ p) = polyEv p fun k => ev v (σ k)
  | [] => by
    rw [subst, polyEv_nil]
    change ((0 : ℤ) : ℝ) = 0
    simp
  | s :: p => by
    rw [subst, ev, ev, ev, ev_subst σ v p, polyEv_cons, ev_monoSub, monoEv,
      Finset.prod_range fun k => ev v (σ k) ^ domDigit k s.1]

end CertExpr

/-! ### Derivatives -/

/-- The partial derivative of a packed polynomial in the variable `k`; `none` when a digit is too
large. -/
def polyDer (k : ℕ) : DomPoly → Option DomPoly
  | [] => some []
  | s :: p => match polyDer k p with
    | none => none
    | some q =>
      bif Nat.beq (domDigit k s.1) 0 then some q else
      let m := Nat.sub s.1 (domVar k)
      bif domSmall m && Nat.beq (Nat.add m (domVar k)) s.1 then
        some ((m, Int.mul s.2 (Int.ofNat (domDigit k s.1))) :: q) else none

theorem monoEv_update (k : Fin 11) (m : ℕ) (v : Fin 11 → ℝ) (x : ℝ) :
    monoEv m (Function.update v k x) =
      x ^ domDigit k m * ∏ j ∈ Finset.univ.erase k, v j ^ domDigit j m := by
  rw [monoEv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem hasDerivAt_polyEv (k : Fin 11) (v : Fin 11 → ℝ) (x : ℝ) : ∀ (p q : DomPoly),
    polyDer k p = some q →
      HasDerivAt (fun x => polyEv p (Function.update v k x)) (polyEv q (Function.update v k x)) x
  | [], q, h => by
    simp only [polyDer, Option.some.injEq] at h
    simpa [← h, polyEv_nil] using hasDerivAt_const x (0 : ℝ)
  | s :: p, q, h => by
    rw [polyDer] at h
    split at h
    · simp at h
    rename_i q' hq'
    have ih := hasDerivAt_polyEv k v x p q' hq'
    simp only [polyEv_cons, monoEv_update]
    cases h0 : Nat.beq (domDigit k s.1) 0 with
    | true =>
      simp only [h0, Bool.cond_true, Option.some.injEq] at h
      have h0' := Nat.eq_of_beq_eq_true h0
      rw [← h]
      simp only [h0', pow_zero]
      simpa using ih.const_add (s.2 * (1 * ∏ j ∈ Finset.univ.erase k, v j ^ domDigit j s.1))
    | false =>
      simp only [h0, Bool.cond_false] at h
      cases h1 : (domSmall (Nat.sub s.1 (domVar k)) &&
          Nat.beq (Nat.add (Nat.sub s.1 (domVar k)) (domVar k)) s.1) with
      | false => simp only [h1, Bool.cond_false, reduceCtorEq] at h
      | true =>
        simp only [h1, Bool.cond_true, Option.some.injEq] at h
        rw [Bool.and_eq_true] at h1
        have h3 : Nat.sub s.1 (domVar k) + domVar k = s.1 := Nat.eq_of_beq_eq_true h1.2
        set m := Nat.sub s.1 (domVar k) with hm
        have hd (j : Fin 11) : domDigit j s.1 = domDigit j m + if j = k then 1 else 0 := by
          rw [← h3, domDigit_add h1.1 (domVar_small k k.2) j.2, domDigit_var k k.2 j j.2]
          simp [Fin.ext_iff]
        have hk : domDigit k s.1 = domDigit k m + 1 := by simpa using hd k
        have hr : ∏ j ∈ Finset.univ.erase k, v j ^ domDigit j s.1 =
            ∏ j ∈ Finset.univ.erase k, v j ^ domDigit j m :=
          Finset.prod_congr rfl fun j hj => by
            rw [hd j, ite_eq_right (Finset.ne_of_mem_erase hj), add_zero]
        rw [← h, polyEv_cons, monoEv_update, hr, hk]
        have e1 : ((Int.mul s.2 (Int.ofNat (domDigit k m + 1)) : ℤ) : ℝ) =
            s.2 * ((domDigit k m + 1 : ℕ) : ℝ) := by
          change ((s.2 * ((domDigit k m + 1 : ℕ) : ℤ) : ℤ) : ℝ) = _
          push_cast; ring
        have hx := (((hasDerivAt_pow (domDigit k m + 1) x).mul_const
          (∏ j ∈ Finset.univ.erase k, v j ^ domDigit j m)).const_mul (s.2 : ℝ)).add ih
        refine hx.congr_deriv ?_
        rw [e1, Nat.add_sub_cancel]
        ring

end QED.TotalProof.Lbl

end
