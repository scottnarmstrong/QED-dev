/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopA.SameList
public import QED.FourLoop.LoopC.Traces.Place5

/-!
# Group IV(a): the target of the reduction

The list of labels of the products without inner photon is known from group IV(c). In this list the
square of the momentum of the massive photon is replaced by the variable of this line minus `T`.

* `moveLabel F κ`: the label of the family `F`;
* `rawTarget`: twice the list of the family `0` plus the list of the family `1`;
* `target`: **the target**, `-1 / 16` times this list, with each label once; the coefficients are
  polynomials in `T` and `d - 4`.
-/

@[expose] public section

open QED.Algebra.RowCert
open QED.Algebra.CompactCert (force)
open QED.FourLoop.TraceKernel (Tab)
open QED.FourLoop.TraceModel (entries tabs block block_succ entries_cons)

namespace QED.FourLoop.LoopA

/-! ### Lists of coefficients -/

/-- The coefficients of `p + (y + 4) q(y)`, from those of `q`. -/
def upStep (l : List ℤ) : ℤ → List ℤ :=
  List.rec (motive := fun _ => ℤ → List ℤ) (fun p => [p])
    (fun c _ ih p => forceInt (Int.add (Int.mul 4 c) p) fun v => v :: ih c) l

/-- The coefficients of `q(y + 4)`. -/
def upFour (l : List ℤ) : List ℤ :=
  List.rec (motive := fun _ => List ℤ) [] (fun c _ ih => upStep ih c) l

/-- The coefficients of `(x - 1) ^ n`, beginning with the highest power, for `n ≤ 3`. -/
def signs : ℕ → List ℤ
  | 0 => [1]
  | 1 => [1, -1]
  | 2 => [1, -2, 1]
  | 3 => [1, -3, 3, -1]
  | _ => []

/-! ### Labels -/

/-- **The label in the family `F`.** The lines of the closed loop and of the electron have other
numbers here, and the line `8` has the power `3`. -/
def moveLabel (F κ : ℕ) : ℕ :=
  Nat.add (Nat.mod κ 4096) (Nat.add (Nat.mul 4096 (Nat.mod (Nat.div κ 16777216) 1048576))
    (Nat.add (Nat.mul 17592186044416 (Nat.mod (Nat.div κ 17592186044416) 16))
      (Nat.add 28717495665819648 (Nat.mul F 72057594037927936))))

/-- The monomials `m y ^ b` times the coefficients `c`, at the keys `k + b`, before the list `r`. -/
def keyRow (m : ℤ) (c : List ℤ) (r : Mono) : ℕ → Mono :=
  List.rec (motive := fun _ => ℕ → Mono) (fun _ => r)
    (fun a _ ih k => forceInt (Int.mul m a) fun v => (k, v) :: force (Nat.succ k) ih) c

/-- The rows for the coefficients `s`; the key rises by `δ` from row to row. -/
def keyRows (δ : ℕ) (m : ℤ) (c : List ℤ) (r : Mono) (s : List ℤ) : ℕ → Mono :=
  List.rec (motive := fun _ => ℕ → Mono) (fun _ => r)
    (fun a _ ih k => forceInt (Int.mul m a) fun v => keyRow v c (force (Nat.add k δ) ih) k) s

/-- One label of the products without mass in the family `F`, with the factor `m`: the power `n` of
the variable of the massive line is replaced by that of the variable minus `T`. -/
def moveEntry (F : ℕ) (m : ℤ) (e : ℕ × List ℤ) (r : Mono) : Mono :=
  force (Nat.mul 256 (moveLabel F e.1)) fun k => keyRows (Nat.add (Nat.mul 256 (Nat.pow 16 F)) 16) m
    (upFour e.2) r (signs (Nat.sub 7 (Nat.mod (Nat.div e.1 (Nat.pow 16 F)) 16))) k

/-- The entries of one packed number, one after the other. -/
def readBlock (kb s w : ℕ) : ℕ → ℕ → List (ℕ × List ℤ)
  | 0, _ => []
  | n + 1, x => (x % 2 ^ kb, (List.range s).map fun j =>
      ((x / 2 ^ (kb + j * w) % 2 ^ w : ℕ) : ℤ) - 2 ^ (w - 1)) ::
        readBlock kb s w n (x / 2 ^ (kb + s * w))

theorem readBlock_eq (kb s w : ℕ) : ∀ n x : ℕ, readBlock kb s w n x = block n kb s w x
  | 0, _ => rfl
  | n + 1, x => by rw [readBlock, block_succ, readBlock_eq kb s w n]

/-- The entries of a packed list. -/
def readTab : Tab → List (ℕ × List ℤ)
  | .nil => []
  | .cons n kb s w x t => readBlock kb s w n x ++ readTab t

theorem readTab_eq : ∀ t : Tab, readTab t = entries t
  | .nil => rfl
  | .cons n kb s w x t => by rw [readTab, readBlock_eq, readTab_eq t, entries_cons]

open LoopC.Traces.Place5 (g5 g6 g7) in
/-- The labels of the products without inner photon, in the family `6` of group IV(c). -/
def bareList : List (ℕ × List ℤ) := readTab g5 ++ (readTab g6 ++ readTab g7)

theorem bareList_eq : bareList = (tabs LoopC.Traces.Place5.lists).flatMap entries := by
  simp only [bareList, readTab_eq]
  change _ = entries LoopC.Traces.Place5.g5 ++ (entries LoopC.Traces.Place5.g6 ++
    (entries LoopC.Traces.Place5.g7 ++ []))
  rw [List.append_nil]

/-- The labels `l` in the family `F`, before the list `r`. -/
def moveAll (F : ℕ) (m : ℤ) (l : List (ℕ × List ℤ)) (r : Mono) : Mono :=
  List.rec (motive := fun _ => Mono) r (fun e _ ih => moveEntry F m e ih) l

/-- **The products with a massive photon**: the outer photon twice, and the middle photon. -/
def rawTarget : Mono := moveAll 0 2 bareList (moveAll 1 1 bareList [])

/-- **The target of the reduction**, with the factor `-1 / 16`. -/
def target : Side := gather (-16) (norm rawTarget) []

/-- **The check of the target**: `-16` times the target is the list of the products. -/
theorem target_check : lowPowers (scale (-16) target) = true ∧
    sameM 10000 (norm (flat (scale (-16) target))) (norm rawTarget) = true := by
  decide +kernel

/-- The value of the target. -/
theorem sideVal_target (V : ℕ → ℂ) (x y : ℂ) :
    -16 * sideVal V x y target = monoVal V x y rawTarget := by
  have h := sideVal_scale V x y (-16) target
  rw [← monoVal_flat V x y target_check.1, ← monoVal_norm,
    monoVal_eq_of_sameM V x y _ _ _ target_check.2, monoVal_norm] at h
  rw [h]
  push_cast
  rfl

end QED.FourLoop.LoopA

end
