/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.FormalTraceList

/-!
# Group IV(d): a program for the table of the open line

The program computes the trace of the open line as a sum of words and compares it with a table.

A letter is a number: `0, …, 3` are vectors, `4, …, 7` the indices of the photons, `8` and `9` two
inner indices. The propagator with the vector `c` is `16 + c`. A monomial is a number with a digit
in base `32` for each of `20` factors: `0, 1, 2` are the lines, `3 + 4 a + b` with `a ≤ b` is the
scalar product of the vectors `a` and `b`, and `19` is the dimension. A key is the number of a
monomial times `2 ^ 16`, plus a digit in base `16` for the letter in the place of each photon.

* `reduced`: a vector or an inner index between two equal propagators is removed;
* `multiplied`: a product of propagators is multiplied out;
* `pairs`: **all pairings of a word of letters**, each added to a search tree;
* `pairsIn`: the same for one of three classes, which depend on the letter in the place of the
  photon `0`;
* `convert`: the squares of the vectors are replaced by the lines, and the inner indices get their
  names;
* `lineCheck`: **the comparison with the table**, for one class.

The functions for the tree are written for the kernel: lists and numbers are computed before they
are used, and all recursions are recursors. Their last argument is what remains to be done with the
tree. These are definitions only.
-/

@[expose] public section

open QED.DimReg.FormalTrace

namespace QED.FourLoop.LoopD.LineRun

/-! ### Lists and numbers -/

/-- `f n`. The kernel computes `n` first. -/
noncomputable def now (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun n _ => f n) (Nat.succ n)

/-- `x` if `c` holds, otherwise `y`. -/
local macro "sel% " c:term:max x:term:max y:term:max : term =>
  `(Bool.rec (motive := fun _ => Bool) $y $x $c)

/-- `f` of the list with the letter `z` in the place of `q`. -/
noncomputable def putThen (q z : ℕ) (l : List ℕ) : (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun f => f [])
    (fun y _ ih f => sel% (Nat.beq y q) (ih fun l => f (z :: l)) (ih fun l => f (y :: l))) l

/-- `f` of the list `pre`, read backwards, followed by `l`. -/
noncomputable def revThen (pre : List ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun l f => f l)
    (fun y _ ih l f => ih (y :: l) f) pre

/-- The factor number `3 + 4 a + b` for the smaller number `a` and the larger number `b`. -/
noncomputable def dotCode (a b : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Nat.pow 32 (Nat.add 3 (Nat.add (Nat.mul 4 b) a)))
    (Nat.pow 32 (Nat.add 3 (Nat.add (Nat.mul 4 a) b))) (Nat.ble a b)

/-- The number of a list of letters. -/
noncomputable def lettersCode (A : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun y _ ih => Nat.add y (Nat.mul 16 ih)) A

/-- The number of times that `q` occurs. -/
noncomputable def occ (q : ℕ) (w : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun y _ ih => Bool.rec (motive := fun _ => ℕ) ih (Nat.succ ih) (Nat.beq y q)) w

/-- The sum of the first `n` digits in base `32`. -/
noncomputable def digitSum (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih k => Nat.add (Nat.mod k 32) (ih (Nat.div k 32))) n

/-- The first letter. -/
noncomputable def first (A : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun c _ _ => c) A

/-- The other letters. -/
noncomputable def rest (A : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun _ r _ => r) A

/-! ### The search tree -/

/-- `f` of the tree with one more term. -/
noncomputable def insertThen (k p m : ℕ) (t : Tree) : (Tree → Bool) → Bool :=
  Tree.rec (motive := fun _ => (Tree → Bool) → Bool) (fun f => f (.node .leaf k p m .leaf))
    (fun l k' p' m' r hl hr f => sel% (Nat.ble (Nat.succ k) k')
      (hl fun l => f (.node l k' p' m' r))
      (sel% (Nat.ble (Nat.succ k') k) (hr fun r => f (.node l k' p' m' r))
        (now (Nat.add p' p) fun p => now (Nat.add m' m) fun m => f (.node l k' p m r)))) t

/-- The number of a key in the tree. The product makes the tree flat. -/
noncomputable def mix (n : ℕ) : ℕ :=
  Nat.mod (Nat.mul n 51344255012061248331478605928713949) (Nat.pow 2 116)

/-- The inverse of `mix`, for numbers less than `2 ^ 116`. -/
noncomputable def unmix (n : ℕ) : ℕ :=
  Nat.mod (Nat.mul n 82770634882560810525026154056415605) (Nat.pow 2 116)

/-- The coefficient `p - m` is added to that of the key `k`, `A`. -/
noncomputable def addKey (A : List ℕ) (k p m : ℕ) (t : Tree) (f : Tree → Bool) : Bool :=
  now (Nat.add (Nat.mul 65536 k) (lettersCode A)) fun k =>
    sel% (Nat.ble (Nat.succ k) (Nat.pow 2 116)) (now (mix k) fun k => insertThen k p m t f) false

/-! ### The pairings -/

/-- The letters `a` and `z` are paired, `q` are the other letters, `A` the letters in the places of
the photons. -/
noncomputable def pairThen (go : List ℕ → List ℕ → ℕ → Bool) (a z : ℕ) (q A : List ℕ) (k : ℕ) :
    Bool :=
  sel% (Nat.ble a 3)
    (sel% (Nat.ble z 3) (now (Nat.add k (dotCode a z)) fun k => go q A k)
      (putThen z a q fun q => putThen z a A fun A => go q A k))
    (sel% (Nat.beq a z) (now (Nat.add k (Nat.pow 32 19)) fun k => go q A k)
      (putThen a z q fun q => putThen a z A fun A => go q A k))

/-- The type of the functions below: the letters to be paired, the letters in the places of the
photons, the monomial, the coefficient as a difference, the tree, and what remains to be done. -/
abbrev Run := List ℕ → List ℕ → ℕ → ℕ → ℕ → Tree → (Tree → Bool) → Bool

/-- The letter `a` is paired with each letter of the last list. The letters of the first list stand
before them, in the other order. -/
noncomputable def pairLoop (go : Run) (a : ℕ) (A : List ℕ) (k : ℕ) (r : List ℕ) :
    List ℕ → ℕ → ℕ → Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → Tree → (Tree → Bool) → Bool)
    (fun _ _ _ t f => f t)
    (fun z post ih pre p m t f => revThen pre post fun q =>
      pairThen (fun q A k => go q A k p m t fun t => ih (z :: pre) m p t f) a z q A k) r

/-- The class of the letters `A`: `0` if the first one is the vector `0`, `1` or `2`; `1` if it is
the vector `3`; `2` if it is an index. -/
noncomputable def cls (A : List ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) 2 1 (Nat.ble (first A) 3)) 0
    (Nat.ble (first A) 2)

/-- **All pairings** of a word with at most `2 n` letters. -/
noncomputable def pairs (n : ℕ) : Run :=
  Nat.rec (motive := fun _ => Run) (fun _ A k p m t f => addKey A k p m t f)
    (fun _ go l A k p m t f => List.rec (motive := fun _ => Bool)
      (addKey A k p m t f) (fun a r _ => pairLoop go a A k r [] m p t f) l) n

/-- `true` if `c` occurs. -/
noncomputable def has (c : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun y _ ih => sel% (Nat.beq y c) true ih) l

/-- `x` if the first letter of `A` can still change, otherwise `y` or `z`: `y` if the class of `A`
is `cl`. -/
noncomputable def choose (cl : ℕ) (l A : List ℕ) (x y z : Bool) : Bool :=
  sel% (Nat.ble (first A) 3) (sel% (Nat.beq (cls A) cl) y z)
    (sel% (has (first A) l) x (sel% (Nat.beq (cls A) cl) y z))

/-- **All pairings** of a word with at most `2 n` letters that belong to the class `cl`. -/
noncomputable def pairsIn (cl n : ℕ) : Run :=
  Nat.rec (motive := fun _ => Run)
    (fun l A k p m t f => choose cl l A false (pairs 0 l A k p m t f) (f t))
    (fun n go l A k p m t f => choose cl l A (List.rec (motive := fun _ => Bool)
      false (fun a r _ => pairLoop go a A k r [] m p t f) l) (pairs (Nat.succ n) l A k p m t f)
        (f t)) n

/-! ### The words -/

/-- A term: an integer, a monomial, and a word. -/
abbrev LineTerm := ℤ × ℕ × List ℕ

/-- The first place of the word where a letter `z`, not that of a photon, stands between two equal
propagators `x`, not that of the vector `3`: the letters before it in the other order, `x`, `z`, and
the letters after it. -/
def find : List ℕ → List ℕ → Option (List ℕ × ℕ × ℕ × List ℕ)
  | pre, x :: z :: y :: c => if x = y ∧ 16 ≤ x ∧ x < 19 ∧ (z < 4 ∨ z = 8 ∨ z = 9) then
      some (pre, x, z, c) else find (x :: pre) (z :: y :: c)
  | _, _ => none

/-- The letter `z` in the place of `q`. -/
def putN (q z y : ℕ) : ℕ := if y = q then z else y

/-- A word with each photon once and each inner index twice or not at all. -/
def Fine (w : List ℕ) : Prop := (∀ c ∈ w, c < 10 ∨ (16 ≤ c ∧ c < 20)) ∧
  (w.count 4 = 1 ∧ w.count 5 = 1 ∧ w.count 6 = 1 ∧ w.count 7 = 1) ∧
  (w.count 8 = 0 ∨ w.count 8 = 2) ∧ (w.count 9 = 0 ∨ w.count 9 = 2)

instance (w : List ℕ) : Decidable (Fine w) := by unfold Fine; infer_instance

/-- **The reduction** in at most `n` steps: `N z N = (q ^ 2 + 1) z + 2 (q · z) N` for a vector `z`,
and the same for an index, for which `q` is put in its other place. -/
noncomputable def reduced : ℕ → LineTerm → List LineTerm
  | 0, t => [t]
  | n + 1, (e, k, w) => if Fine w ∧ digitSum 20 k ≤ 20 then
      match find [] w with
      | none => [(e, k, w)]
      | some (pre, x, z, c) => reduced n (e, k + 32 ^ (x - 16), pre.reverse ++ z :: c) ++
          if z < 4 then reduced n (2 * e, k + dotCode (x - 16) z, pre.reverse ++ x :: c)
          else reduced n (2 * e, k, (pre.reverse ++ x :: c).map (putN z (x - 16)))
    else [(e, k, w)]

/-- **A product of propagators, multiplied out.** The letters before the word are in the list `pre`,
in the other order. Words with an odd number of letters are left out. -/
def multiplied (k : ℕ) : List ℕ → List ℕ → ℤ → List LineTerm
  | [], pre, e => if pre.length % 2 = 1 then [] else [(e, k, pre.reverse)]
  | x :: w, pre, e => if x < 16 then multiplied k w (x :: pre) e else
      multiplied k w pre e ++ multiplied k w ((x - 16) :: pre) (-e)

/-! ### The comparison -/

/-- All words of a list. The trace of the empty word is `4`. -/
noncomputable def allPairs (cl : ℕ) (W : List LineTerm) : Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t f => f t)
    (fun a _ ih t f => now (Int.toNat (4 * a.1)) fun p => now (Int.toNat (4 * -a.1)) fun m =>
      now a.2.1 fun k => putThen 16 16 a.2.2 fun l =>
        pairsIn cl 6 l [4, 5, 6, 7] k p m t fun t => ih t f) W

/-- One step of `convert`; `ih` are the next steps, `x₀`, …, `x₃` the four squares and `y₀`, `y₁`,
`y₂` the lines, as monomials. -/
noncomputable def convertStep (x₀ x₁ x₂ x₃ y₀ y₁ y₂ : ℕ) (A : List ℕ)
    (ih : ℕ → ℕ → ℕ → Tree → (Tree → Bool) → Bool) (k p m : ℕ) (t : Tree) (f : Tree → Bool) :
    Bool :=
  sel% (Nat.beq (Nat.mod (Nat.div k x₀) 32) 0) (sel% (Nat.beq (Nat.mod (Nat.div k x₁) 32) 0)
      (sel% (Nat.beq (Nat.mod (Nat.div k x₂) 32) 0)
        (sel% (Nat.beq (Nat.mod (Nat.div k x₃) 32) 0) (addKey A k p m t f)
          (now (Nat.sub k x₃) fun k => ih k m p t f))
        (now (Nat.sub k x₂) fun k => now (Nat.add k y₂) fun k₁ =>
          ih k₁ p m t fun t => ih k m p t f))
      (now (Nat.sub k x₁) fun k => now (Nat.add k y₁) fun k₁ =>
        ih k₁ p m t fun t => ih k m p t f))
    (now (Nat.sub k x₀) fun k => now (Nat.add k y₀) fun k₁ =>
      ih k₁ p m t fun t => ih k m p t f)

/-- The squares of the vectors are replaced: that of `3` is `-1`, the others are the line minus
`1`. -/
noncomputable def convert (n : ℕ) (A : List ℕ) : ℕ → ℕ → ℕ → Tree → (Tree → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Tree → (Tree → Bool) → Bool) (fun _ _ _ _ _ => false)
    (fun _ ih => convertStep (Nat.pow 32 3) (Nat.pow 32 8) (Nat.pow 32 13) (Nat.pow 32 18)
      (Nat.pow 32 0) (Nat.pow 32 1) (Nat.pow 32 2) A ih) n

/-- The first letter of the list that is an index different from `12`, or `12`. -/
noncomputable def firstIndex (A : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 12 (fun y _ ih => Bool.rec (motive := fun _ => ℕ)
    (Bool.rec (motive := fun _ => ℕ) y ih (Nat.beq y 12)) ih (Nat.ble y 3)) A

/-- The two indices of a word get the names `12` and `13`, in this order. -/
noncomputable def namesThen (A : List ℕ) (f : List ℕ → Bool) : Bool :=
  sel% (Nat.beq (occ 12 A) 0) (now (firstIndex A) fun q => putThen q 12 A fun A =>
    sel% (Nat.beq (occ 13 A) 0) (now (firstIndex A) fun q =>
      sel% (Nat.beq q 12) (f A) (putThen q 13 A f)) false) false

/-- The four digits of a number. -/
def fourDigits (a : ℕ) : List ℕ := [a % 16, a / 16 % 16, a / 256 % 16, a / 4096 % 16]

/-- One term, converted: the monomial `n` and the four letters `A`. -/
noncomputable def convertWord (A : List ℕ) (n p m : ℕ) (t : Tree) (f : Tree → Bool) : Bool :=
  sel% (Nat.ble (digitSum 20 n) 30)
    (putThen 16 16 A fun A => namesThen A fun A => convert 32 A n p m t f) false

/-- One key, converted; `N` is the number `65536`. -/
noncomputable def convertKey (N k p m : ℕ) (t : Tree) (f : Tree → Bool) : Bool :=
  now k fun k => now (Nat.div k N) fun n => convertWord (fourDigits (Nat.mod k N)) n p m t f

/-- All terms of the tree `s`, converted. -/
noncomputable def convertAll (s : Tree) : Tree → (Tree → Bool) → Bool :=
  Tree.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t f => f t)
    (fun _ k p m _ hl hr t f => hl t fun t => convertKey 65536 (unmix k) p m t fun t => hr t f) s

/-- The factors of the table as factors of the monomials. -/
def symbolIndex (i : ℕ) : ℕ := [0, 1, 2, 4, 5, 9, 6, 10, 14].getD i 0

/-- The monomial with the number `n` of the table. -/
def tableCode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => if n = 0 then 0 else tableCode m (n / 16) + 32 ^ symbolIndex (n % 16 - 1)

/-- The letter of a word of the table: `1, 3, 5, 7` are the vectors, `8` and `9` the indices. -/
def letterCode (c : ℕ) : ℕ := if c < 8 then c / 2 else c + 4

/-- The coefficient `c` is subtracted from that of the key `k`, `A`. -/
noncomputable def subKey (A : List ℕ) (k : ℕ) (c : ℤ) (t : Tree) (f : Tree → Bool) : Bool :=
  now (Int.toNat (-c)) fun p => now (Int.toNat c) fun m => addKey A k p m t f

/-- The three powers of the dimension of one row of the table; `D` is the dimension as a
monomial. -/
noncomputable def subRow (D : ℕ) (A : List ℕ) (k : ℕ) (x y z : ℤ) (t : Tree)
    (f : Tree → Bool) : Bool :=
  now k fun k => subKey A k x t fun t => subKey A (Nat.add k D) y t fun t =>
    subKey A (Nat.add (Nat.add k D) D) z t f

/-- The rows of one word of the table are subtracted. -/
noncomputable def subWord (A : List ℕ) (s : List (ℕ × ℤ × ℤ × ℤ)) :
    Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t f => f t)
    (fun c _ ih t f => subRow (Nat.pow 32 19) A (tableCode 8 c.1) c.2.1 c.2.2.1 c.2.2.2 t
      fun t => ih t f) s

/-- The words of the class `cl` of the table are subtracted. -/
noncomputable def subTable (cl : ℕ) (T : List (List ℕ × List (ℕ × ℤ × ℤ × ℤ))) :
    Tree → (Tree → Bool) → Bool :=
  List.rec (motive := fun _ => Tree → (Tree → Bool) → Bool) (fun t f => f t)
    (fun a _ ih t f => putThen 16 16 (a.1.map letterCode) fun A =>
      sel% (Nat.beq (cls A) cl) (subWord A a.2 t fun t => ih t f) (ih t f)) T

/-- **The comparison** of the words `W` with the table `T`, for the class `cl`. -/
noncomputable def lineCheck (cl : ℕ) (W : List LineTerm)
    (T : List (List ℕ × List (ℕ × ℤ × ℤ × ℤ))) : Bool :=
  allPairs cl W .leaf fun s => subTable cl T .leaf fun t => convertAll s t Tree.zero

end QED.FourLoop.LoopD.LineRun

end
