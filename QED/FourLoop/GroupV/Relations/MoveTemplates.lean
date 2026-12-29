/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.Relations.CertificateFiles

/-!
# Move Templates

Computes a packed template from the change of momenta and the list of numerator indices.
-/

@[expose] public section

open QED.DimReg.GaussCert QED.FourLoop.GroupV QED.Algebra.CompactCert
namespace QED.FourLoop.GroupV.Relations
/-! A term of a polynomial with integer coefficients is one number `key 2^64 + pos 2^32 + neg`:
`key = Σ 256^b` over the variables, coefficient `pos - neg`;
a polynomial is a list of terms with ascending keys. -/
/-- the sum of two polynomials -/
noncomputable def mrg (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun l2 => l2) (fun a r ih l2 => List.rec
    (List.cons a r) (fun b r2 ih2 =>
    Bool.rec (Bool.rec (List.cons b ih2) (List.cons a (ih (List.cons b r2))) (Nat.ble a b))
      (List.cons (Nat.add a (Nat.land b 0xffffffffffffffff)) (ih r2)) (Nat.ble (Nat.xor a b)
      0xffffffffffffffff)) l2) l
/-- a term of a form: `± (m+1)` times the variable with the key `k`, here `k 2^64` is stored -/
inductive Ft where
  | p (k m : ℕ)
  | n (k m : ℕ)
/-- a polynomial times a term of a form -/
noncomputable def mul1 (u : Ft) (E : List ℕ) : List ℕ :=
  Ft.rec (fun k m => Nat.rec (List.rec List.nil (fun t _ ih => List.cons (Nat.add t k) ih) E)
    (fun m' _ => List.rec List.nil (fun t _ ih => List.cons (Nat.add (Nat.add t k)
    (Nat.mul (Nat.land t 0xffffffffffffffff) (Nat.succ m'))) ih) E) m)
    (fun k m => List.rec List.nil (fun t _ ih => List.cons (Nat.add (Nat.add
      (Nat.shiftLeft (Nat.shiftRight t 64) 64) k)
      (Nat.mul (Nat.add (Nat.shiftLeft (Nat.land t 0xffffffff) 32) (Nat.shiftRight
        (Nat.land t 0xffffffffffffffff) 32)) (Nat.succ m))) ih) E) u
/-- a polynomial times a form -/
noncomputable def mulT (f : List Ft) (E : List ℕ) : List ℕ := List.rec List.nil
  (fun u r ih => List.rec (mul1 u E) (fun _ _ _ => mrg (mul1 u E) ih) r) f
/-- entry of a list of lists -/
noncomputable def nthL {α : Type} (l : List (List α)) (i : ℕ) : List α := Nat.rec
  (motive := fun _ => List (List α) → List α) (fun l => List.rec [] (fun a _ _ => a) l)
  (fun _ ih l => ih (List.rec [] (fun _ t _ => t) l)) i l
/-- the product of the forms with the numbers in `is` -/
noncomputable def expT (fs : List (List Ft)) (is : List ℕ) : List ℕ := List.rec
  (List.cons 0x100000000 List.nil) (fun a _ ih => mulT (nthL fs a) ih) is
/-- the lane of the term `u` of the images with the number `n`: label minus the key, number,
coefficient with the opposite sign -/
noncomputable def lane1 (u n : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add 0x2020202020202020202020202020000 (Nat.shiftLeft n 133))
    (Bool.rec (Nat.sub (Nat.land u 0xffffffff) (Nat.shiftRight (Nat.land u 0xffffffffffffffff) 32))
      (Nat.add (Nat.sub (Nat.shiftRight (Nat.land u 0xffffffffffffffff) 32) (Nat.land u 0xffffffff))
      (Nat.shiftLeft 1 190))
      (Nat.ble (Nat.land u 0xffffffff) (Nat.shiftRight (Nat.land u 0xffffffffffffffff) 32))))
        (Nat.shiftLeft (Nat.shiftRight u 64) 16)
/-- the segments with at most 20 lanes: `t` lanes of the segment `g` are filled, with the sum `K`
and the mask `O` of the images; `w` is the mask of the own label -/
noncomputable def segsT (o : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List Sg :=
  List.rec (fun _ _ K O w => List.cons (Sg.M O (Nat.mul o K) w) List.nil) (fun u _ ih t g K O w =>
    Bool.rec (ih (Nat.succ t) g (Nat.add K (Nat.shiftLeft (lane1 u (Nat.add (Nat.mul 32 g) t))
      (Nat.mul 192 t))) (Nat.add O (Nat.shiftLeft 1 (Nat.mul 192 t))) w)
      (List.cons (Sg.M O (Nat.mul o K) w) (ih 1 (Nat.succ g) (lane1 u (Nat.mul 32 (Nat.succ g)))
        1 0)) (Nat.beq t 20)) l
/-- the numbers of the template: own label times `D`, minus the images; `o` has a 1 for each row -/
noncomputable def movS (o : ℕ) (fs : List (List Ft)) (is : List ℕ) (D : ℕ) : List Sg := segsT o
  (expT fs is) 1 0 (Nat.add 0x2020202020202020202020202020000 D) 0 1
end QED.FourLoop.GroupV.Relations
