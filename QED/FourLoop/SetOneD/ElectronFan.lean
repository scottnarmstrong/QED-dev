/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.ElectronFanSets
import Mathlib.Tactic.NormNum

/-!
# The fan of the orderings of ten items

The ten items are the two photon parameters, the six electron parameters, `1 / y ^ 2` and `1`, in
this order. A set of items is coded by the binary digits of a natural number, and `bv` is its ray in
the nine variables. An ordering of the items gives nine sets, its proper initial segments.

* `fanStatement`: every point with positive coordinates is a combination, with nonnegative
  coefficients, of the nine rays of one ordering.
* `chainStatement`: the nine sets of an ordering are proper, not empty and nested.
* `BraidOK`: the finite conditions on a table and its rays that give a majorant.

The proofs are the case `N = 8` of `Fan.cover` and `Fan.chain`.
-/

@[expose] public section

open Finset QED.ThreeLoopE.ThmR

namespace QED.FourLoop.QuenchedLoop.Electron

/-- The ray of the set `b` in the nine variables `t₁, t₂, α₀, …, α₅, y`. -/
def bv (b : ℕ) : List ℤ :=
  (List.range 8).map (fun i => 2 * (bit b i - bit b 9)) ++ [bit b 9 - bit b 8]

/-- The set of the first `k + 1` items in the ordering `σ`. -/
def chainSet (σ : Equiv.Perm (Fin 10)) (k : Fin 9) : ℕ :=
  ∑ j : Fin 10, if j ≤ k.castSucc then 2 ^ (σ j : ℕ) else 0

/-- **The fan covers all parameters.** A statement, proved as `fanStatement` below. -/
def FanStatement : Prop :=
  ∀ α : Fin 9 → ℝ, (∀ i, 0 < α i) → ∃ (σ : Equiv.Perm (Fin 10)) (s : Fin 9 → ℝ), (∀ j, 0 ≤ s j) ∧
    ∀ i : Fin 9, -Real.log (α i) = ∑ j, s j * (((bv (chainSet σ j)).getD i 0 : ℤ) : ℝ)

/-- **The sets of an ordering are proper, not empty and nested.** A statement, proved as
`chainStatement` below. -/
def ChainStatement : Prop :=
  ∀ (σ : Equiv.Perm (Fin 10)) (j k : Fin 9),
    0 < chainSet σ j ∧ chainSet σ j < 1023 ∧ Nested (chainSet σ j) (chainSet σ k)

/-! ### The conditions on a table -/

/-- The support of a monomial in the first eight variables. -/
def supp (m : List ℕ) : ℕ := (m.take 8).foldr (fun a s => 2 * s + a) 0

/-- Exponents at most one, one common power of `y`, and the exchange axiom for the supports. -/
def exch (p : Poly) : Bool :=
  let l := p.map fun m => supp m.1
  (p.all fun m => (m.1.take 8).all (· ≤ 1)) &&
    (p.all fun m => m.1.getD 8 0 == ((p.headD ([], 0)).1.getD 8 0)) &&
    l.all fun a => l.all fun b => (List.range 8).all fun i => !(a.testBit i && !b.testBit i) ||
      (List.range 8).any fun j => b.testBit j && !a.testBit j && l.contains (a - 2 ^ i + 2 ^ j)

/-- **The conditions on a table `S` and its rays `R b`.** Each of them is a finite computation.
* `wf`: sizes, positive coefficients and ranges.
* `poly`: every polynomial has the exchange property.
* `ray`: on every ray the stated orders are lower bounds for the orders of the monomials and each is
  attained (no mask is `0`), the leading terms cancel, and the margin is right.
* `cls`: the classes of a ray are a partition of the terms that are not flat.
* `sign`: a piece of an exponent does not change its sign between nested sets.
* `group`: the terms of a class agree on every nested set. -/
structure BraidOK (S : Data) (R : ℕ → Ray) : Prop where
  wf : S.wfOK 9 = true
  poly : ∀ p ∈ S.P, p ≠ [] ∧ (∀ m ∈ p, m.1.length = 9) ∧ exch p = true
  ray : ∀ b, 0 < b → b < 1023 → (R b).v = bv b ∧ S.rayF (R b) = true ∧ S.rayV (R b) = true ∧
    S.margOK 1 6 1 34 (R b) = true ∧ 0 ∉ (R b).ms
  cls : ∀ b, 0 < b → b < 1023 →
    (R b).cls.flatten.Perm ((List.range S.terms.length).filter fun i => !(R b).flat (S.tm i))
  sign : ∀ b c, 0 < b → b < 1023 → 0 < c → c < 1023 → Nested b c → ∀ X ∈ S.terms, ∀ e ∈ X.ex,
    0 ≤ (R b).pc e * (R c).pc e
  group : ∀ b c, 0 < b → b < 1023 → 0 < c → c < 1023 → Nested b c → ∀ g ∈ (R b).cls,
    ∀ i ∈ g, ∀ j ∈ g, (R c).flat (S.tm i) = (R c).flat (S.tm j) ∧
      (R c).oP.getD (S.tm i).u 0 = (R c).oP.getD (S.tm j).u 0

/-! ### The special case of eight parameters of lines -/

theorem fanStatement : FanStatement := fun α _ => Fan.cover (N := 8) α

theorem chainStatement : ChainStatement := fun σ j k =>
  have h := Fan.chain (N := 8) σ j k
  ⟨h.1, Nat.lt_of_succ_lt_succ (h.2.1.trans_eq (by norm_num)), h.2.2⟩

/-- `BraidOK` is the case of eight parameters, the radius `1 / 6` and the margin `1 / 34`. -/
theorem BraidOK.sets {S : Data} {R : ℕ → Ray} (h : BraidOK S R) :
    Fan.SetsOK 8 1 6 1 34 S R where
  wf := h.wf
  poly := h.poly
  ray b h0 h1 := h.ray b h0 (by lia)
  cls b h0 h1 := h.cls b h0 (by lia)
  sign b c h0 h1 h2 h3 := h.sign b c h0 (by lia) h2 (by lia)
  group b c h0 h1 h2 h3 := h.group b c h0 (by lia) h2 (by lia)

end QED.FourLoop.QuenchedLoop.Electron
