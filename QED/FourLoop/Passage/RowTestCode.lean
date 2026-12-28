/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.Passage.RowTest

/-!
# Stored numbers for the test at a singular point

The multipliers and the entries of the rows are stored in few large numbers. `blockCode` decodes
them, each coefficient once, and then runs the test `blockOk` of a block of functions.

* `rows`: the entries of a function in all rows, for its orders;
* `mults`: the multipliers;
* `blockCode_eq`: the test of the stored numbers is the test of the decoded lists;
* `SingTest.of_codes`: the tests of all stored blocks together.
-/

@[expose] public section

namespace QED.FourLoop.Passage.Packed

open QED.Quadrature.ComplexPanel

noncomputable section

variable {β γ δ : Type}

/-- The value of `f` at the images of a list, where `g x` hands the image of `x` to a function. -/
def withMap (g : δ → (γ → β) → β) (l : List δ) : (List γ → β) → β :=
  List.rec (motive := fun _ => (List γ → β) → β) (fun f => f [])
    (fun x _ ih f => g x fun y => ih fun l => f (y :: l)) l

theorem withMap_eq {g : δ → (γ → β) → β} {v : δ → γ} (h : ∀ x f, g x f = f (v x)) :
    ∀ (l : List δ) (f : List γ → β), withMap g l f = f (l.map v)
  | [], _ => rfl
  | x :: l, f => (h x _).trans (withMap_eq h l fun l => f (v x :: l))

/-! ### The rows -/

/-- The value of `f` at `m` polynomials, and at the rest of the number. Each polynomial has five
bits for the number of the coefficients, and then the coefficients, which have `w` bits and are
stored plus `H`; the number `A` is `2 ^ w`. -/
def withLens (w A H : ℕ) (m : ℕ) : ℕ → (List (List ℤ) → ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (List ℤ) → ℕ → β) → β) (fun x f => f [] x)
    (fun _ ih x f => bindN (Nat.mod x 32) fun g => bindN (Nat.shiftRight x 5) fun x =>
      withDigs w A H g x fun p x => ih x fun l x => f (p :: l) x) m

/-- The value of `f` at the entries for `n` orders. -/
def withOrds (w A H : ℕ) (m : ℕ) (n : ℕ) : ℕ → (List (List (List ℤ)) → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List (List (List ℤ)) → β) → β) (fun _ f => f [])
    (fun _ ih x f => withLens w A H m x fun q x => ih x fun l => f (q :: l)) n

/-- **The entries of functions.** For each function the number of its orders and the number with the
coefficients are given. -/
def rows (w : ℕ) (m : ℕ) (Y : List (ℕ × ℕ)) : List (List (List (List ℤ))) :=
  Y.map fun y => withOrds w (2 ^ w) (2 ^ w.pred) m y.1 y.2 id

theorem withLens_eq (w A H m : ℕ) : ∀ {β : Type} (x : ℕ) (f : List (List ℤ) → ℕ → β),
    withLens w A H m x f = f (withLens w A H m x Prod.mk).1 (withLens w A H m x Prod.mk).2 := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    intro β x f
    have h {β : Type} (f : List (List ℤ) → ℕ → β) : withLens w A H (m + 1) x f =
        withDigs w A H (Nat.mod x 32) (Nat.shiftRight x 5) fun p x =>
          withLens w A H m x fun l x => f (p :: l) x := by
      change bindN (Nat.mod x 32) (fun g => bindN (Nat.shiftRight x 5) fun x =>
        withDigs w A H g x fun p x => withLens w A H m x fun l x => f (p :: l) x) = _
      rw [bindN_eq, bindN_eq]
    replace h {β : Type} (f : List (List ℤ) → ℕ → β) : withLens w A H (m + 1) x f = _ :=
      (h f).trans ((withDigs_eq w A H _ _ _).trans (ih _ _))
    rw [h Prod.mk]
    exact h f

theorem withOrds_eq (w A H : ℕ) (m : ℕ) (n : ℕ) : ∀ {β : Type} (x : ℕ)
    (f : List (List (List ℤ)) → β), withOrds w A H m n x f = f (withOrds w A H m n x id) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro β x f
    have h {β : Type} (f : List (List (List ℤ)) → β) : withOrds w A H m (n + 1) x f = _ :=
      (withLens_eq w A H m x fun q x => withOrds w A H m n x fun l => f (q :: l)).trans (ih _ _)
    rw [h id]
    exact h f

/-! ### The multipliers -/

/-- The value of `f` at `n` uses. Each use has twelve bits for the number `c + C * k`, where `c` is
the identity and `k` the order, and then the factor, which has `w` bits and is stored plus `H`. -/
def withUses (C w A H : ℕ) (n : ℕ) : ℕ → (List Use → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (List Use → β) → β) (fun _ f => f [])
    (fun _ ih x f => bindN (Nat.mod x 4096) fun i => bindN (Nat.shiftRight x 12) fun x =>
      bindZ (Int.subNatNat (Nat.mod x A) H) fun z => bindN (Nat.mod i C) fun c =>
        bindN (Nat.div i C) fun k => bindN (Nat.shiftRight x w) fun x =>
          ih x fun l => f (⟨c, k, z⟩ :: l)) n

/-- **The multipliers**: for each order and each equation the number of the uses and the number in
which they are stored. -/
def mults (C w : ℕ) (Z : List (List (List (ℕ × ℕ)))) : List (List (List (List Use))) :=
  Z.map (List.map (List.map fun z => withUses C w (2 ^ w) (2 ^ w.pred) z.1 z.2 id))

theorem withUses_eq (C w A H n : ℕ) : ∀ {β : Type} (x : ℕ) (f : List Use → β),
    withUses C w A H n x f = f (withUses C w A H n x id) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro β x f
    have h {β : Type} (f : List Use → β) : withUses C w A H (n + 1) x f =
        withUses C w A H n ((x.shiftRight 12).shiftRight w) fun l =>
          f (⟨(x.mod 4096).mod C, (x.mod 4096).div C,
            Int.subNatNat (Nat.mod (x.shiftRight 12) A) H⟩ :: l) := by
      change bindN (Nat.mod x 4096) (fun i => bindN (Nat.shiftRight x 12) fun x =>
        bindZ (Int.subNatNat (Nat.mod x A) H) fun z => bindN (Nat.mod i C) fun c =>
          bindN (Nat.div i C) fun k => bindN (Nat.shiftRight x w) fun x =>
            withUses C w A H n x fun l => f (⟨c, k, z⟩ :: l)) = _
      simp only [bindZ_eq, bindN_eq]
    replace h {β : Type} (f : List Use → β) : withUses C w A H (n + 1) x f = _ :=
      (h f).trans (ih _ _)
    rw [h id]
    exact h f

/-! ### The test -/

/-- **The test of the data** with stored multipliers of `w` bits, for `C` identities. -/
def dataCode (d : Data) (C w : ℕ) (Z : List (List (List (ℕ × ℕ)))) (N : ℕ) : Bool :=
  bindN (Nat.pow 2 w) fun A => bindN (Nat.pow 2 (Nat.pred w)) fun H =>
    withMap (withMap (withMap fun z => withUses C w A H z.1 z.2)) Z fun ms =>
      dataOk { d with ms } N

/-- **The test of a block** with stored multipliers of `w` bits, a stored system with `O` orders,
and stored rows with coefficients of `v` bits, whose polynomials belong to `r` rows. -/
def blockCode (d : Data) (C w : ℕ) (Z : List (List (List (ℕ × ℕ)))) (N j m O : ℕ) (X : List ℕ)
    (v r : ℕ) (Y : List (ℕ × ℕ)) : Bool :=
  bindN (Nat.pow 2 w) fun A => bindN (Nat.pow 2 (Nat.pred w)) fun H =>
    withMap (withMap (withMap fun z => withUses C w A H z.1 z.2)) Z fun ms =>
      withCols O X fun S => bindN (Nat.pow 2 v) fun A => bindN (Nat.pow 2 (Nat.pred v)) fun H =>
        withMap (fun y => withOrds v A H r y.1 y.2) Y fun Q => blockOk { d with ms } N j m S Q

theorem withMults_eq (C w : ℕ) (Z : List (List (List (ℕ × ℕ))))
    (f : List (List (List (List Use))) → β) :
    withMap (withMap (withMap fun z => withUses C w (2 ^ w) (2 ^ w.pred) z.1 z.2)) Z f =
      f (mults C w Z) :=
  withMap_eq (withMap_eq (withMap_eq
    (v := fun z => withUses C w (2 ^ w) (2 ^ w.pred) z.1 z.2 id)
    fun z f => withUses_eq C w _ _ z.1 z.2 f)) Z f

theorem withRows_eq (v m : ℕ) (Y : List (ℕ × ℕ))
    (f : List (List (List (List ℤ))) → β) :
    withMap (fun y => withOrds v (2 ^ v) (2 ^ v.pred) m y.1 y.2) Y f = f (rows v m Y) :=
  withMap_eq (v := fun y => withOrds v (2 ^ v) (2 ^ v.pred) m y.1 y.2 id)
    (fun y f => withOrds_eq v _ _ m y.1 y.2 f) Y f

theorem dataCode_eq (d : Data) (C w : ℕ) (Z : List (List (List (ℕ × ℕ)))) (N : ℕ) :
    dataCode d C w Z N = dataOk { d with ms := mults C w Z } N := by
  rw [dataCode, bindN_eq, bindN_eq]
  exact withMults_eq ..

theorem blockCode_eq (d : Data) (C w : ℕ) (Z : List (List (List (ℕ × ℕ)))) (N j m O : ℕ)
    (X : List ℕ) (v r : ℕ) (Y : List (ℕ × ℕ)) :
    blockCode d C w Z N j m O X v r Y =
      blockOk { d with ms := mults C w Z } N j m (cols O X) (rows v r Y) := by
  rw [blockCode, bindN_eq, bindN_eq]
  refine (withMults_eq C w Z _).trans ?_
  rw [withCols_eq, bindN_eq, bindN_eq]
  exact withRows_eq v r Y _

/-- The tests of a list of stored blocks, from the function `j` on. A block is the number of its
functions, the stored columns and the stored rows. -/
def CodesOk (d : Data) (C w : ℕ) (Z : List (List (List (ℕ × ℕ)))) (N O v m : ℕ) :
    ℕ → List (ℕ × List ℕ × List (ℕ × ℕ)) → Prop
  | _, [] => True
  | j, B :: l => blockCode d C w Z N j B.1 O B.2.1 v m B.2.2 = true ∧
      CodesOk d C w Z N O v m (j + B.1) l

theorem CodesOk.blocks {d : Data} {C w : ℕ} {Z : List (List (List (ℕ × ℕ)))} {N O v m : ℕ}
    : ∀ {l : List (ℕ × List ℕ × List (ℕ × ℕ))} {j : ℕ},
    CodesOk d C w Z N O v m j l → BlocksOk { d with ms := mults C w Z } N j
      (l.map fun B => (B.1, cols O B.2.1, rows v m B.2.2))
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨(blockCode_eq ..).symm.trans h.1, CodesOk.blocks h.2⟩

/-- **The tests of the stored blocks** give all tests, for the columns and the rows of all blocks
together. -/
theorem SingTest.of_codes {d : Data} {C w : ℕ} {Z : List (List (List (ℕ × ℕ)))} {N O v m : ℕ}
    (h : dataCode d C w Z N = true) (l : List (ℕ × List ℕ × List (ℕ × ℕ)))
    (hl : CodesOk d C w Z N O v m 0 l) (hN : (l.map (·.1)).sum = N) :
    SingTest { d with ms := mults C w Z } N (cols O (l.flatMap (·.2.1)))
      (rows v m (l.flatMap (·.2.2))) := by
  have h1 := SingTest.of_blocks ((dataCode_eq ..).symm.trans h) _ hl.blocks
    (by rw [List.map_map]; exact hN)
  have h2 : (l.map fun B => (B.1, cols O B.2.1, rows v m B.2.2)).flatMap (·.2.1) =
      cols O (l.flatMap (·.2.1)) := by simp [cols, List.flatMap_map, List.map_flatMap]
  have h3 : (l.map fun B => (B.1, cols O B.2.1, rows v m B.2.2)).flatMap (·.2.2) =
      rows v m (l.flatMap (·.2.2)) := by simp [rows, List.flatMap_map, List.map_flatMap]
  rwa [h2, h3] at h1

end

end QED.FourLoop.Passage.Packed
