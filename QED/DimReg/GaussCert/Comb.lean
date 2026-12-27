/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.Run

/-!
# Kernel checks of sums of multiples of combinations

A combination is a list of keys with polynomials as coefficients (`cmb`). `checkI` is a finite check
that a sum of multiples of combinations is zero, for arbitrary values of the keys. `checkC` is the
same check for the values of the labels of a problem, where the relations of a certificate
(`Stp`) may be used. The multiples are given as lists of factors, which are not multiplied out.
-/

@[expose] public section

open QED.Algebra.CompactCert

namespace QED.DimReg.GaussCert

/-- A polynomial in two variables, a list of monomials. -/
abbrev PolyXY := List (ℕ × ℕ × ℤ)

/-- A combination of keys with polynomials as coefficients. -/
abbrev CombL := List (ℕ × PolyXY)

/-- The value of a combination. -/
def cmb (I : ℕ → ℂ) (x y : ℂ) (E : CombL) : ℂ := (E.map fun p => evL p.2 x y * I p.1).sum

/-- The product of the values of polynomials. -/
def facs (x y : ℂ) (F : List PolyXY) : ℂ := (F.map fun f => evL f x y).prod

/-- The sum of the multiples `u.1` of the combinations `u.2`. -/
def cmbs (I : ℕ → ℂ) (x y : ℂ) (C : List (List PolyXY × CombL)) : ℂ :=
  (C.map fun u => facs x y u.1 * cmb I x y u.2).sum

/-- The highest first exponent. -/
noncomputable def polyG (l : PolyXY) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun u _ ih => cif Nat.ble u.1 ih then ih else u.1) l

/-- Adds a term, times the polynomial with the value `v`, the bound `n` and the degree `g`. -/
noncomputable def mulK (W D : ℕ) (v : ℤ) (n g : ℕ) (p : ℕ × PolyXY) : Act := fun T c =>
  Bool.and (Nat.blt (Nat.add g (polyG p.2)) D) (forceZ (Int.mul v (polyZ W D p.2)) fun v =>
    force (Nat.mul n (polyN p.2)) fun n => T.add p.1 v n c)

/-- Adds a combination, times a product. -/
noncomputable def facK (W D : ℕ) (E : CombL) (F : List PolyXY) : ℤ → ℕ → ℕ → Act :=
  List.rec (motive := fun _ => ℤ → ℕ → ℕ → Act) (fun v n g => acts (mulK W D v n g) E)
    (fun f _ ih v n g T c => forceZ (Int.mul v (polyZ W D f)) fun v =>
      force (Nat.mul n (polyN f)) fun n => force (Nat.add g (polyG f)) fun g => ih v n g T c) F

/-- Adds the multiple `u.1` of the combination `u.2`. -/
noncomputable def cmbK (W D : ℕ) (u : List PolyXY × CombL) : Act :=
  facK W D u.2 u.1 (Int.ofNat (nat_lit 1)) (nat_lit 1) (nat_lit 0)

/-- **The check** that a sum of multiples of combinations is zero, with the tree `T` of all keys. -/
noncomputable def checkI (W D : ℕ) (T : T) (C : List (List PolyXY × CombL)) : Bool :=
  Bool.and (Nat.blt (nat_lit 0) D) (Bool.and T.empty
    (force (Nat.shiftLeft (nat_lit 1) (Nat.pred W)) fun B => acts (cmbK W D) C T fun T =>
      Bool.and (Nat.blt (nat_lit 0) W) (T.zeros B)))

/-- **The check** that a sum of multiples of combinations of labels is zero, by the steps `l`. -/
noncomputable def checkC {P : Prob} (W D : ℕ) (T : T) (C : List (List PolyXY × CombL))
    (l : List (Stp P)) : Bool :=
  Bool.and (Nat.blt (nat_lit 0) D) (Bool.and T.empty
    (force (Nat.add (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1000003)) fun X =>
      force (Nat.pow X D) fun Y =>
        force (Nat.shiftLeft (nat_lit 1) (Nat.pred W)) fun B =>
          acts (cmbK W D) C T fun T => acts (Stp.run X Y D) l T fun T =>
            Bool.and (Nat.blt (nat_lit 0) W) (T.zeros B)))

/-! ### Rules -/

section Rules

variable {I : ℕ → ℂ} {x y : ℂ}

@[simp] theorem cmb_nil : cmb I x y [] = 0 := rfl

@[simp] theorem cmb_cons (p : ℕ × PolyXY) (E : CombL) :
    cmb I x y (p :: E) = evL p.2 x y * I p.1 + cmb I x y E := rfl

theorem cmb_append (E E' : CombL) : cmb I x y (E ++ E') = cmb I x y E + cmb I x y E' := by
  simp [cmb]

@[simp] theorem facs_nil : facs x y [] = 1 := rfl

@[simp] theorem facs_cons (f : PolyXY) (F : List PolyXY) :
    facs x y (f :: F) = evL f x y * facs x y F := rfl

@[simp] theorem cmbs_nil : cmbs I x y [] = 0 := rfl

@[simp] theorem cmbs_cons (u : List PolyXY × CombL) (C) :
    cmbs I x y (u :: C) = facs x y u.1 * cmb I x y u.2 + cmbs I x y C := rfl

end Rules

/-! ### Soundness -/

section Sound

variable {W D e : ℕ} {x y : ℂ} {I : ℕ → ℂ}

theorem polyG_le : ∀ l : PolyXY, ∀ u ∈ l, u.1 ≤ polyG l
  | [], _, h => absurd h List.not_mem_nil
  | w :: l, u, h => by
    have h1 : polyG (w :: l) = cif Nat.ble w.1 (polyG l) then polyG l else w.1 := rfl
    have h2 : w.1 ≤ polyG (w :: l) ∧ polyG l ≤ polyG (w :: l) := by
      rw [h1]
      cases h3 : Nat.ble w.1 (polyG l)
      · have : ¬ w.1 ≤ polyG l := fun h4 => by
          rw [Nat.ble_eq_true_of_le h4] at h3; exact Bool.false_ne_true h3.symm
        exact ⟨le_rfl, (not_le.1 this).le⟩
      · exact ⟨Nat.le_of_ble_eq_true h3, le_rfl⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact h2.1
    · exact (polyG_le l u h).trans h2.2

theorem mulK_ok {v : ℤ} {n g : ℕ} {b : ℂ} (hv : Good W D g x y v n b) :
    ∀ (E : CombL) (T : T) (c : GaussCert.T → Bool) (a : ℂ), acts (mulK W D v n g) E T c = true →
      T.Rep W D (D - 1) x y I a → ∃ T', c T' = true ∧
        T'.Rep W D (D - 1) x y I (a + b * cmb I x y E)
  | [], T, _, _, H, hT => ⟨T, H, by simpa using hT⟩
  | p :: E, T, c, a, H, hT => by
    have H' : (Nat.blt (g + polyG p.2) D && forceZ (v * polyZ W D p.2) fun v' =>
      force (n * polyN p.2) fun n' => T.add p.1 v' n' fun T => acts (mulK W D v n g) E T c) =
        true := H
    rw [Bool.and_eq_true, forceZ_eq, force_eq, polyZ_eq, polyN_eq] at H'
    have h0 : g + polyG p.2 < D := by simpa using H'.1
    obtain ⟨T₁, h3, h4⟩ := T.add_sound ((hv.mul (Good.of_list (x := x) (y := y) p.2
      (polyG_le p.2))).mono (e' := D - 1) (by omega)) H'.2 hT
    obtain ⟨T', h5, h6⟩ := mulK_ok hv E _ _ _ h3 h4
    refine ⟨T', h5, ?_⟩
    rw [cmb_cons]
    convert h6 using 1
    ring

theorem facK_ok (E : CombL) : ∀ (F : List PolyXY) {v : ℤ} {n g : ℕ} {b : ℂ}
    (_ : Good W D g x y v n b) (T : T) (c : GaussCert.T → Bool) (a : ℂ),
      facK W D E F v n g T c = true → T.Rep W D (D - 1) x y I a → ∃ T', c T' = true ∧
        T'.Rep W D (D - 1) x y I (a + b * facs x y F * cmb I x y E)
  | [], v, n, g, b, hv, T, c, a, H, hT => by
    rw [facs_nil, mul_one]
    exact mulK_ok hv E T c a H hT
  | f :: F, v, n, g, b, hv, T, c, a, H, hT => by
    have H' : (forceZ (v * polyZ W D f) fun v => force (n * polyN f) fun n =>
      force (g + polyG f) fun g => facK W D E F v n g T c) = true := H
    rw [forceZ_eq, force_eq, force_eq, polyZ_eq, polyN_eq] at H'
    obtain ⟨T', h5, h6⟩ := facK_ok E F (hv.mul (Good.of_list (x := x) (y := y) f (polyG_le f)))
      T c a H' hT
    exact ⟨T', h5, by rwa [facs_cons, ← mul_assoc b]⟩

theorem cmbK_ok : ∀ (C : List (List PolyXY × CombL)) (T : T) (c : GaussCert.T → Bool) (a : ℂ),
    acts (cmbK W D) C T c = true → T.Rep W D (D - 1) x y I a → ∃ T', c T' = true ∧
      T'.Rep W D (D - 1) x y I (a + cmbs I x y C)
  | [], T, _, _, H, hT => ⟨T, H, by simpa using hT⟩
  | u :: C, T, c, a, H, hT => by
    have H' : facK W D u.2 u.1 1 1 0 T (fun T => acts (cmbK W D) C T c) = true := H
    have h1 : Good W D 0 x y 1 1 1 := by simpa using Good.int (W := W) (D := D) (x := x) (y := y) 1
    obtain ⟨T₁, h3, h4⟩ := facK_ok (I := I) u.2 u.1 h1 T _ a H' hT
    obtain ⟨T', h5, h6⟩ := cmbK_ok C _ _ _ h3 h4
    refine ⟨T', h5, ?_⟩
    rw [cmbs_cons]
    convert h6 using 1
    ring

/-- **A sum of multiples of combinations that passes the check is zero.** -/
theorem checkI_sound {T : T} {C : List (List PolyXY × CombL)} (h : checkI W D T C = true)
    (I : ℕ → ℂ) (x y : ℂ) : cmbs I x y C = 0 := by
  have h' : (Nat.blt 0 D && (T.empty && force (1 <<< (W - 1)) fun B => acts (cmbK W D) C T fun T =>
      (Nat.blt 0 W && T.zeros B))) = true := h
  simp only [force_eq, Nat.one_shiftLeft, Bool.and_eq_true] at h'
  obtain ⟨h0, h1, h2⟩ := h'
  have hD : 0 < D := by simpa using h0
  obtain ⟨T₁, h3, h4⟩ := cmbK_ok (I := I) (x := x) (y := y) C T _ 0 h2
    (T.start_sound (T.start_of_empty h1))
  rw [Bool.and_eq_true] at h3
  have hW : 0 < W := by simpa using h3.1
  have h7 := T₁.zeros_sound (b := 2 ^ (W - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hW])
    (by omega) h3.2 h4
  rwa [zero_add] at h7

/-- **A sum of multiples of combinations of labels that passes the check is zero.** -/
theorem checkC_sound {P : Prob} {d t : ℝ} (hP : P.Good d t) {T : T}
    {C : List (List PolyXY × CombL)} {l : List (Stp P)} (h : checkC W D T C l = true) :
    cmbs (P.value d t) (d : ℂ) (t : ℂ) C = 0 := by
  have h' : (Nat.blt 0 D && (T.empty && force (1 <<< W + 1000003) fun X => force (X ^ D) fun Y =>
      force (1 <<< (W - 1)) fun B => acts (cmbK W D) C T fun T =>
        acts (Stp.run X Y D) l T fun T => (Nat.blt 0 W && T.zeros B))) = true := h
  simp only [force_eq, Nat.one_shiftLeft, bs_eq, Bool.and_eq_true] at h'
  obtain ⟨h0, h1, h2⟩ := h'
  have hD : 0 < D := by simpa using h0
  obtain ⟨T₁, h3, h4⟩ := cmbK_ok (I := P.value d t) (x := (d : ℂ)) (y := (t : ℂ)) C T _ 0 h2
    (T.start_sound (T.start_of_empty h1))
  obtain ⟨T₂, h5, h6⟩ := acts_ok (Stp.run_ok hP) l _ _ _ h3 h4
  rw [Bool.and_eq_true] at h5
  have hW : 0 < W := by simpa using h5.1
  have h7 := T₂.zeros_sound (b := 2 ^ (W - 1)) (by rw [← pow_succ', Nat.sub_add_cancel hW])
    (by omega) h5.2 h6
  rwa [zero_add] at h7

end Sound

end QED.DimReg.GaussCert
