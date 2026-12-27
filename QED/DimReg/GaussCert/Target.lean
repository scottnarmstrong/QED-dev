/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Slope

/-!
# Kernel checks of reductions

The left side of a reduction is a polynomial `q` times a combination of products of linear forms,
applied to one label; the right side is a combination `E` of labels. `checkT` starts with the
difference of both sides and removes it with the steps of `check`. So `q` and the coefficients of
the left side are stored separately, and the products are never written out.

* `Tgt`: a coefficient, and the forms.
* `checkT`: the check; `checkT_sound`: what it proves.
-/

@[expose] public section

open QED.Algebra.CompactCert

namespace QED.DimReg.GaussCert

/-- A term of the left side: a polynomial and a product of linear forms. -/
abbrev Tgt := List (ℕ × ℕ × ℤ) × List Lin

variable {P : Prob} {W D A : ℕ} {d t : ℝ}

/-- The forms belong to the variables of the sector `k`. -/
def formsIn (P : Prob) (k : ℕ) (ls : List Lin) : Bool :=
  ls.all fun ℓ => ℓ.cs.all fun u => decide (u.1 < (P.sec k).N + (P.sec k).M)

/-- Adds a term of the left side, times the polynomial with the value `v` and the bound `n`. -/
noncomputable def tgtK (P : Prob) (Y W D κ : ℕ) (v : ℤ) (n : ℕ) (p : Tgt) : Act := fun T c =>
  Bool.and (polyD D p.1) (forceZ (Int.mul v (polyZ W D p.1)) fun v =>
    force (Nat.mul n (polyN p.1)) fun n => expand Y P p.2 v n κ T c)

/-- Subtracts a term of the right side. -/
noncomputable def subT (W D : ℕ) (p : ℕ × List (ℕ × ℕ × ℤ)) : Act := fun T c =>
  Bool.and (polyD D p.2) (forceZ (Int.neg (polyZ W D p.2)) fun v => force (polyN p.2) fun n =>
    T.add p.1 v n c)

/-- **The check** that `q` times the terms `l₀`, applied to the label `κ`, is the combination `E`.
The degree of `q` in the first variable is below `A`. The bounds `D` and `W` are those of
`check`; the bound for the terms of `l₀` is `D + 1 - A`. The base `B ^ D` is that of `D`. -/
noncomputable def checkT {P : Prob} (W D A : ℕ) (T : T) (κ : ℕ) (q : List (ℕ × ℕ × ℤ))
    (l₀ : List Tgt) (E : List (ℕ × List (ℕ × ℕ × ℤ))) (l : List (Stp P)) : Bool :=
  Bool.and (Bool.and (Nat.blt (nat_lit 0) A) (Nat.ble A D)) (Bool.and T.empty (Bool.and (polyD A q)
    (Bool.and (l₀.all fun p => Bool.and (formsIn P (secOf κ) p.2)
        (polyD (Nat.sub (Nat.succ D) A) p.1))
      (force (Nat.add (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1000003)) fun X =>
        force (Nat.pow X D) fun Y =>
          force (Nat.shiftLeft (nat_lit 1) (Nat.pred W)) fun B =>
            forceZ (polyZ W D q) fun v => force (polyN q) fun n =>
              acts (tgtK P Y W D κ v n) l₀ T fun T => acts (subT W D) E T fun T =>
                acts (Stp.run X Y D) l T fun T =>
                  Bool.and (Nat.blt (nat_lit 0) W) (T.zeros B)))))

theorem Good.neg {K : Type*} [CommRing K] {x y : K} {e n : ℕ} {v : ℤ} {a : K}
    (h : Good W D e x y v n a) : Good W D e x y (-v) n (-a) := by
  have h1 := h.mul (Good.int (W := W) (D := D) (e := 0) (x := x) (y := y) (-1))
  simpa using h1

theorem subT_ok {I : ℕ → ℂ} {y : ℂ} : ∀ (E : List (ℕ × List (ℕ × ℕ × ℤ))) (T : T)
    (c : GaussCert.T → Bool) (a : ℂ), acts (subT W D) E T c = true →
      T.Rep W D (D - 1) (d : ℂ) y I a → ∃ T', c T' = true ∧ T'.Rep W D (D - 1) (d : ℂ) y I
        (a - (E.map fun p => evL p.2 (d : ℂ) y * I p.1).sum)
  | [], T, _, _, H, hT => ⟨T, H, by simpa using hT⟩
  | p :: E, T, c, a, H, hT => by
    have H' : (polyD D p.2 && forceZ (-(polyZ W D p.2)) fun v => force (polyN p.2) fun n =>
      T.add p.1 v n fun T => acts (subT W D) E T c) = true := H
    rw [Bool.and_eq_true, forceZ_eq, force_eq, polyZ_eq, polyN_eq] at H'
    obtain ⟨T₁, h3, h4⟩ := T.add_sound
      (Good.of_list (x := (d : ℂ)) (y := y) p.2 (polyD_iff H'.1)).neg H'.2 hT
    obtain ⟨T', h5, h6⟩ := subT_ok E _ _ _ h3 h4
    refine ⟨T', h5, ?_⟩
    rw [List.map_cons, List.sum_cons]
    convert h6 using 1
    ring

theorem tgtK_ok (hK : ∀ k, (P.sec k).N + (P.sec k).M ≤ 9) {κ e₀ n : ℕ} {v : ℤ} {b : ℂ}
    (he : e₀ + (D + 1 - A - 1) ≤ D - 1) (hv : Good W D e₀ (d : ℂ) (t : ℂ) v n b) :
    ∀ (l₀ : List Tgt), (l₀.all fun p => formsIn P (secOf κ) p.2 && polyD (D + 1 - A) p.1) = true →
      ∀ (T : T) (c : GaussCert.T → Bool) (a : ℂ),
        acts (tgtK P (bs W ^ D) W D κ v n) l₀ T c = true →
          T.Rep W D (D - 1) (d : ℂ) (t : ℂ) (P.value d t) a → ∃ T', c T' = true ∧
            T'.Rep W D (D - 1) (d : ℂ) (t : ℂ) (P.value d t) (a + b *
              (l₀.map fun p => evL p.1 (d : ℂ) (t : ℂ) * prodVal P d t p.2 κ).sum)
  | [], _, T, _, _, H, hT => ⟨T, H, by simpa using hT⟩
  | p :: l₀, h, T, c, a, H, hT => by
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    have H' : (polyD D p.1 && forceZ (v * polyZ W D p.1) fun v' => force (n * polyN p.1) fun n' =>
      expand (bs W ^ D) P p.2 v' n' κ T fun T =>
        acts (tgtK P (bs W ^ D) W D κ v n) l₀ T c) = true := H
    rw [Bool.and_eq_true, forceZ_eq, force_eq, polyZ_eq, polyN_eq] at H'
    have h1 := (hv.mul (Good.of_list (x := (d : ℂ)) (y := (t : ℂ)) p.1 (polyD_iff h.1.2))).mono he
    have h2 : ∀ ℓ ∈ p.2, ℓ.In P (κ / 16 ^ 9) := by
      intro ℓ hℓ u hu
      have h3 := h.1.1
      simp only [formsIn, List.all_eq_true, decide_eq_true_eq, secOf_eq] at h3
      exact h3 ℓ hℓ u hu
    obtain ⟨T₁, h3, h4⟩ := expand_ok hK h2 _ _ _ _ _ _ _ rfl H'.2 h1 hT
    obtain ⟨T', h5, h6⟩ := tgtK_ok hK he hv l₀ h.2 _ _ _ h3 h4
    refine ⟨T', h5, ?_⟩
    rw [List.map_cons, List.sum_cons]
    convert h6 using 1
    ring

/-- **A checked reduction.** -/
theorem checkT_sound (hP : P.Good d t) {T : T} {κ : ℕ} {q : List (ℕ × ℕ × ℤ)} {l₀ : List Tgt}
    {E : List (ℕ × List (ℕ × ℕ × ℤ))} {l : List (Stp P)}
    (h : checkT W D A T κ q l₀ E l = true) :
    evL q (d : ℂ) (t : ℂ) *
        (l₀.map fun p => evL p.1 (d : ℂ) (t : ℂ) * prodVal P d t p.2 κ).sum =
      (E.map fun p => evL p.2 (d : ℂ) (t : ℂ) * P.value d t p.1).sum := by
  have h' : ((Nat.blt 0 A && Nat.ble A D) && (T.empty && (polyD A q &&
      ((l₀.all fun p => formsIn P (secOf κ) p.2 && polyD (D + 1 - A) p.1) &&
      force (1 <<< W + 1000003) fun X => force (X ^ D) fun Y => force (1 <<< (W - 1)) fun B =>
        forceZ (polyZ W D q) fun v => force (polyN q) fun n =>
          acts (tgtK P Y W D κ v n) l₀ T fun T => acts (subT W D) E T fun T =>
            acts (Stp.run X Y D) l T fun T => (Nat.blt 0 W && T.zeros B))))) = true := h
  simp only [force_eq, forceZ_eq, Nat.one_shiftLeft, bs_eq, Bool.and_eq_true] at h'
  obtain ⟨⟨hA', hD'⟩, h1, hq, hl, h2⟩ := h'
  have hA : 0 < A := by simpa using hA'
  have hAD : A ≤ D := by simpa using hD'
  rw [polyZ_eq, polyN_eq] at h2
  have key : ∃ T', (acts (subT W D) E T' fun T => acts (Stp.run (bs W) (bs W ^ D) D) l T fun T =>
      (Nat.blt 0 W && T.zeros (2 ^ (W - 1)))) = true ∧
      T'.Rep W D (D - 1) (d : ℂ) (t : ℂ) (P.value d t) (0 + evL q (d : ℂ) (t : ℂ) *
        (l₀.map fun p => evL p.1 (d : ℂ) (t : ℂ) * prodVal P d t p.2 κ).sum) := by
    exact tgtK_ok (A := A) hP.le (by omega)
      (Good.of_list (x := (d : ℂ)) (y := (t : ℂ)) q (polyD_iff hq))
      l₀ (by simpa using hl) _ _ _ h2 (T.start_sound (T.start_of_empty h1))
  obtain ⟨T₀, h3, h4⟩ := key
  obtain ⟨T₁, h5, h6⟩ := subT_ok E _ _ _ h3 h4
  obtain ⟨T₂, h7, h8⟩ := acts_ok (Stp.run_ok hP) l _ _ _ h5 h6
  rw [Bool.and_eq_true] at h7
  have hW : 0 < W := by simpa using h7.1
  have h9 := T₂.zeros_sound (b := 2 ^ (W - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hW])
    (by omega) h7.2 h8
  rw [zero_add] at h9
  exact sub_eq_zero.1 h9

end QED.DimReg.GaussCert
