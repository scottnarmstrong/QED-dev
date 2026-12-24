/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.MovingWordPackedFamily

/-!
# Two steps of the check by derivatives

The target of a first step has at every word a sum of products of words at infinity in the limit
letters. If these letters move in a second variable, every such sum is the input of a second step.
`nodesOk` checks all of them with one table: the words of the table of the second step are the
atoms of the first. `Nodes` has the results in the shape of the target of the first step, and
`Nodes.Ok.value` gives the value of that target in both variables.
-/

@[expose] public section

namespace QED.Polylog

open Set MwordSum MwordTable

namespace MwordPacked

/-- Results of the second step, in the shape of a target. -/
inductive Nodes
  | nil
  | node (m : Sum) (F : Target) (sub next : Nodes)

/-- A sum of atoms as a sum of products of moving words, with the empty word in the variable. -/
noncomputable def Sum.shift (m : Sum) : Sum :=
  Sum.rec (motive := fun _ => Sum) .nil
    (fun key a b _ ih => .cons (Nat.mul 16777216 key) a b ih) m

/-- Every constant of the target `T` has the value given in `N`. -/
noncomputable def nodesOk (W : Table) (fuel : ℕ) (T : Target) : Nodes → Bool :=
  Target.rec (motive := fun _ => Nodes → Bool)
    (fun N => Nodes.rec (motive := fun _ => Bool) true (fun _ _ _ _ _ _ => false) N)
    (fun _ m _ _ is ix N => Nodes.rec (motive := fun _ => Bool) false (fun m' F f n _ _ =>
      cond (check W fuel m.shift m' F) (cond (is f) (ix n) false) false) N) T

/-- Value of the results: `Y` evaluates the words of the first step, `Z` those of the second. -/
noncomputable def Nodes.value (A : ℕ → ℝ) (Z : List ℕ → ℝ) : Target → Nodes → (List ℕ → ℝ) → ℝ
  | .node k _ f n, .node m' F f' n', Y =>
    (m'.eval (digitProd A) + F.value A Z) * Y [k] + Nodes.value A Z f f' (fun v => Y (k :: v)) +
      Nodes.value A Z n n' Y
  | _, _, _ => 0

/-- The meaning of `nodesOk`: `V` evaluates the moving words of the second step. -/
def Nodes.Ok (V A : ℕ → ℝ) (Z : List ℕ → ℝ) : Target → Nodes → Prop
  | .nil, .nil => True
  | .node _ m f n, .node m' F f' n' =>
    m.eval (digitProd V) = m'.eval (digitProd A) + F.value A Z ∧ Nodes.Ok V A Z f f' ∧
      Nodes.Ok V A Z n n'
  | _, _ => False

variable {V A : ℕ → ℝ} {Z Y : List ℕ → ℝ}

theorem Sum.eval_shift (hZ : Z [] = 1) (m : Sum) :
    m.shift.eval (keyVal Z V) = m.eval (digitProd V) := by
  induction m with
  | nil => rfl
  | cons key a b m ih =>
    change ((a : ℝ) - b) * keyVal Z V (16777216 * key) + m.shift.eval (keyVal Z V) = _
    rw [ih, Sum.eval, keyVal, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num)]
    simp [keyWord, hZ]

/-- The target of the first step in both variables. -/
theorem Nodes.Ok.value {T : Target} {N : Nodes} (h : Nodes.Ok V A Z T N) (Y : List ℕ → ℝ) :
    T.value V Y = Nodes.value A Z T N Y := by
  induction T generalizing N Y with
  | nil => cases N <;> rfl
  | node k m f n iF ix =>
    cases N with
    | nil => exact h.elim
    | node m' F f' n' => rw [Target.value, Nodes.value, h.1, iF h.2.1, ix h.2.2]

/-- **The second step for all words of a target**, if the check of the second step is sound for
the values `V`, `A`, `Z`. -/
theorem Nodes.Ok.of_check {W : Table} {fuel : ℕ} (hZ : Z [] = 1)
    (h : ∀ {E m : Sum} {F : Target}, check W fuel E m F = true →
      E.eval (keyVal Z V) = m.eval (digitProd A) + F.value A Z)
    {T : Target} {N : Nodes} (hN : nodesOk W fuel T N = true) : Nodes.Ok V A Z T N := by
  induction T generalizing N with
  | nil => cases N with
    | nil => trivial
    | node => exact absurd hN (by simp [nodesOk])
  | node k m f n iF ix =>
    cases N with
    | nil => exact absurd hN (by simp [nodesOk])
    | node m' F f' n' =>
      change cond (check W fuel m.shift m' F) (cond (nodesOk W fuel f f') (nodesOk W fuel n n')
        false) false = true at hN
      cases h1 : check W fuel m.shift m' F with
      | false => rw [h1] at hN; exact absurd hN (by simp)
      | true =>
        cases h2 : nodesOk W fuel f f' with
        | false => rw [h1, h2] at hN; exact absurd hN (by simp)
        | true =>
          rw [h1, h2] at hN
          exact ⟨by rw [← h h1, Sum.eval_shift hZ], iF h2, ix hN⟩

end MwordPacked

open MwordPacked

variable {T : MwordTable} {W At : Table} {G : Gaps} {B s y : ℝ} {c c' K : ℕ → ℝ → ℝ} {Λ : ℕ → ℝ}

/-- The second step for a family of moving words. -/
theorem MwordFamily.nodes_of_ok (h : MwordFamily T B s c c' K Λ) (hT : T.ok = true)
    (hG : G.Good T) (hW : W.Rows fun w d m => rowOk T G W At w d m = true)
    (hL : W.Rows fun w _ _ => WordOk T (dec 5 w)) {fuel : ℕ} (hy : y ∈ Ioo 0 B) {F : Target}
    {N : Nodes} (hN : nodesOk W fuel F N = true) :
    Nodes.Ok (fun id => mwordInf ((dec 5 (W.code id)).map (c · y))) (atomV Λ At)
      (fun v => mwordK K 0 (v.map Nat.pred) y) F N :=
  .of_check (by simp) (fun hE => h.packed_eq hT hG hW hL hE hy) hN

end QED.Polylog

end
