/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.StartMastersWord
public import QED.FourLoop.SetOneD.Num.StartMastersCheck
public import QED.FourLoop.SetOneD.Num.StartLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sum of the loops with two photons: checks

`word_ok`: the tables of the masters and of the sum of the loops satisfy the linear relation
between them through `s ^ 9`. `wordCoeff_ok`: the coefficients of `s ^ 2`, …, `s ^ 9` in the table
of the sum are `48` times those in `twoTable`.
-/

@[expose] public section

open QED.FourLoop.QuenchedLoop.Num.Red
open QED.Quadrature.ListPoly (ev ev_nil ev_cons)

namespace QED.FourLoop.QuenchedLoop.Num

/-- **The relation between the tables**, up to the order `13` in `s`. -/
theorem word_ok : ∀ v : Fin 3, combK 440 112 13 masterDen (masterTab v) (wordTab v) 3 wordDen
    wordRow = true := by decide +kernel

/-- The orders of the masters suffice. -/
theorem wordRow_order : ∀ e ∈ wordRow, e.1 < 36 ∧ 12 ≤ e.2.1 + (masterRow e.1).M := by
  decide +kernel

/-! ### The coefficients -/

/-- The numbers for the product of some polynomials in `ε`. -/
noncomputable def prodK (W D : ℕ) : List (List ℤ) → (Po → Bool) → Bool
  | [], c => c (.nat 1)
  | r :: rs, c => prodK W D rs fun P => rdK W D 1 [r] fun r => muK W D 1 r P c

theorem prodK_ok {W D : ℕ} : ∀ rs : List (List ℤ),
    Gives W D 1 (prodK W D rs) fun _ ε => denV rs ε
  | [], c, h => ⟨_, h, (nat_ok 1).of_eq fun _ _ => by simp [denV]⟩
  | r :: rs, c, h => by
    obtain ⟨P, h1, hP⟩ := prodK_ok rs _ h
    obtain ⟨r', h2, hr⟩ := rdK_ok _ _ h1
    obtain ⟨x, h3, hx⟩ := muK_ok hr hP _ h2
    exact ⟨x, h3, hx.of_eq fun s ε => by simp [pv_cons, denV_cons]⟩

/-- **The check of an identity** `x b = n a r_0 ⋯ r_k c_0 ⋯ c_m`. -/
noncomputable def coefK (W D n : ℕ) (x b a : List ℤ) (rs : List (List ℤ)) : Bool :=
  prodK W D rs fun P => rdK W D 1 [a] fun a => muK W D 1 a P fun a => muK W D 1 a (.nat n) fun a =>
    negK (2 ^ (W * D * 1) - 1) a fun a => rdK W D 1 [x] fun x => rdK W D 1 [b] fun b =>
      muK W D 1 x b fun x => addK x a fun x => testK W D 1 x

theorem coefK_ok {W D n : ℕ} {x b a : List ℤ} {rs : List (List ℤ)}
    (h : coefK W D n x b a rs = true) (ε : ℝ) :
    ev x ε * ev b ε = n * (ev a ε * denV rs ε) := by
  obtain ⟨P, h1, hP⟩ := prodK_ok rs _ h
  obtain ⟨a', h2, ha⟩ := rdK_ok _ _ h1
  obtain ⟨a1, h3, ha1⟩ := muK_ok ha hP _ h2
  obtain ⟨a2, h4, ha2⟩ := muK_ok ha1 (nat_ok _) _ h3
  obtain ⟨a3, h5, ha3⟩ := negK_ok ha2 _ h4
  obtain ⟨x', h6, hx⟩ := rdK_ok _ _ h5
  obtain ⟨b', h7, hb⟩ := rdK_ok _ _ h6
  obtain ⟨y, h8, hy⟩ := muK_ok hx hb _ h7
  obtain ⟨z, h9, hz⟩ := addK_ok hy ha3 _ h8
  have h10 := dvd_of_test (ε := ε) (c := 1) (P := Polynomial.C (ev x ε * ev b ε -
    n * (ev a ε * denV rs ε))) hz h9 one_ne_zero fun s => by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, pv_cons, pv_nil, Polynomial.eval_C]
      ring
  rw [pow_one, Polynomial.X_dvd_iff, Polynomial.coeff_C_zero] at h10
  linarith

/-- **The coefficients of the sum** are `48` times those in the table of the limits. -/
theorem wordCoeff_ok : ∀ k : Fin 9, 1 ≤ (k : ℕ) → ∀ v : Fin 3,
    coefK 1200 200 48 ((wordTab v).getD (k + 1) []) (twoTable k v).2 (twoTable k v).1
      (masterDen.take (k + 2)) = true := by
  decide +kernel

theorem twoTable_zero : ∀ v : Fin 3, (twoTable 0 v).1 = [] := by decide +kernel

end QED.FourLoop.QuenchedLoop.Num

end
