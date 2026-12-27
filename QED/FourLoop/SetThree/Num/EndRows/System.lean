/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Quadrature.EndRowLink
public import QED.FourLoop.SetThree.Num.PathSystem
public import QED.FourLoop.SetThree.Num.FinalA

/-!
# The limit system as a system for the rows at a singular end

`endSys` is the system of the `50` functions of `Final`, and of the integral as the function with
the number `50`, in the form of `EndRow.Cert.Sys`. The denominators are multiplied out.
-/

@[expose] public section

open Finset
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)
open QED.Quadrature.EndRow (lmul lscale ev_lmul ev_lscale)
open QED.Quadrature.EndRow.Cert (Sys)
open QED.Quadrature.ComplexPanel (RowD)
open QED.FourLoop.QuenchedLoop.Num.Red (pv pv_cons pv_nil mon)

namespace QED.FourLoop.SetThree.Num.EndRows

/-- The product of powers of polynomials. -/
def prodL : List (List (List ℤ)) → List ℕ → List ℤ := List.rec (fun _ => [1]) (fun f _ ih e =>
  Nat.rec (ih e.tail) (fun _ r => lmul (f.headD []) r) (e.headD 0))

/-- A list with zeros at the end. -/
def pad (k : ℕ) (l : List ℤ) : List ℤ := l ++ List.replicate k 0

theorem ev_pad (k : ℕ) (x : ℝ) : ∀ l : List ℤ, ev (pad k l) x = ev l x
  | [] => by
    rw [pad, List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, ev_cons, ih, ev_nil]; simp
  | c :: l => by
    have h : pad k (c :: l) = c :: pad k l := rfl
    rw [h, ev_cons, ev_cons, ev_pad k x l]

theorem prodL_cons (f : List (List ℤ)) (F : List (List (List ℤ))) (k : ℕ) (e : List ℕ) (x : ℝ) :
    ev (prodL (f :: F) (k :: e)) x = ev (f.headD []) x ^ k * ev (prodL F e) x := by
  have h : ∀ k, ev (Nat.rec (prodL F e) (fun _ r => lmul (f.headD []) r) k : List ℤ) x =
      ev (f.headD []) x ^ k * ev (prodL F e) x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (Nat.rec (prodL F e) (fun _ r => lmul (f.headD []) r) (k + 1) : List ℤ) =
        lmul (f.headD []) (Nat.rec (prodL F e) (fun _ r => lmul (f.headD []) r) k) := rfl
      rw [h1, ev_lmul, ih, pow_succ]
      ring
  exact h k

/-- The product at `t = 0`. -/
theorem ev_prodL (T : ℝ) : ∀ (F : List (List (List ℤ))) (e : List ℕ),
    ev (prodL F e) T = mon F e 0 T
  | [], e => by
    have h : mon [] e 0 T = 1 := by cases e <;> rfl
    rw [h]
    simp [prodL, ev_cons, ev_nil]
  | f :: F, [] => by
    have h : ∀ F : List (List (List ℤ)), ev (prodL F []) T = 1 := by
      intro F
      induction F with
      | nil => simp [prodL, ev_cons, ev_nil]
      | cons f F ih => exact ih
    rw [h]
    rfl
  | f :: F, k :: e => by
    rw [prodL_cons, ev_prodL T F e, mon]
    congr 2
    rcases f with _ | ⟨c, f⟩
    · simp [pv_nil, ev_nil]
    · simp [pv_cons]

/-- The numerators of the system. -/
def num (i l : ℕ) : List ℤ := cond (Nat.blt i 50) ((Final.am.getD i []).getD l [])
  (cond (Nat.beq l 0) [-8, -2, 1] (cond (Nat.beq l 50) [0, -6] []))

/-- The denominators of the system. -/
def den (i : ℕ) : List ℤ := pad 2 (cond (Nat.blt i 50)
  (lscale (Final.ak.getD i 0) (prodL Final.fac (Final.ae.getD i []))) [0, 0, -12, 3])

/-- The system, with the powers `h` for the functions `0` and `50`. -/
def endSys (h : ℕ) : Sys := ⟨num, den, fun i => cond (or (Nat.beq i 0) (Nat.beq i 50)) h 0⟩

/-- The system of the functions `1, ..., 49`, with the numbers `0, ..., 48`. -/
def innerSys : Sys := ⟨fun i l => num (i + 1) (l + 1), fun i => den (i + 1), fun _ => 0⟩

theorem ev_den {i : ℕ} (hi : i < 50) (T : ℝ) :
    ev (den i) T = Final.ak.getD i 0 * mon Final.fac (Final.ae.getD i []) 0 T := by
  have h : Nat.blt i 50 = true := Nat.ble_eq_true_of_le hi
  rw [den, ev_pad, h, Bool.cond_true, ev_lscale, ev_prodL]
  push_cast
  rfl

theorem ev_den_last (T : ℝ) : ev (den 50) T = 3 * (T * (T * (T - 4))) := by
  have h : den 50 = pad 2 [0, 0, -12, 3] := rfl
  rw [h, ev_pad]
  simp only [ev_cons, ev_nil]
  push_cast
  ring

/-- **The matrix of the limit system** is the one of `endSys`. Only the lists of the matrix `A` are
used. -/
theorem a_eq {S : SysData} (hn : S.n = 50) (hF : S.F = Final.fac) (hk : S.ak = Final.ak)
    (he : S.ae = Final.ae) (hm : ∀ i < 50, ∀ j < 50,
      (S.am.getD i []).getD j [] = (Final.am.getD i []).getD j []) (h : ℕ) (T : ℝ)
    (i j : Fin S.n) :
    (endSys h).a T i j = S.reduction.A T i j := by
  have hi : (i : ℕ) < 50 := hn ▸ i.2
  have hj : (j : ℕ) < 50 := hn ▸ j.2
  have h1 : Nat.blt i 50 = true := Nat.ble_eq_true_of_le hi
  change ev (num i j) T / ev (den i) T = ev ((S.am.getD i []).getD j []) T /
    S.den (S.ak.getD i 0) (S.ae.getD i []) 4 T
  rw [ev_den hi, num, h1, Bool.cond_true, hm i hi j hj, SysData.den, hk, he, hF, sub_self]

end QED.FourLoop.SetThree.Num.EndRows
end
