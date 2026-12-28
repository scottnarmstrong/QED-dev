/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.ExtraRows
public import QED.FourLoop.LoopB.SolvedPortions

/-!
# Relations from two equations for one derivative

Two tables of certificates can have two different equations for the derivative of the same
function. The combination without the derivative is a relation between the functions. No table has
a certificate for it. The relation is stored among those of a solution and is tested here.

* `Form.cols`: a form in other columns, without the zeros at the end of its polynomials;
* `Portion.vanishes_cols`: the form of a certificate in the columns of the common list;
* `Bits.of_cmb`: **a stored form that is a combination of forms in the common list tends to
  zero**, as a statement about the bit of its number.
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.Passage

open QED.Algebra.RowCert QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.LoopB.NumberB

variable {bad : Finset ℝ} {K N K' N' : ℕ} {s τ : ℕ → ℕ}

/-- A polynomial without the zeros at its end. -/
def cutZeros : List ℤ → List ℤ :=
  List.rec [] fun a _ ih => bif and ih.isEmpty (Int.beq' a 0) then [] else a :: ih

theorem evp_cutZeros (x : ℝ) : ∀ l : List ℤ, evp (cutZeros l) x = evp l x
  | [] => rfl
  | a :: l => by
    have ih := evp_cutZeros x l
    have hc (a : ℤ) (l : List ℤ) : evp (a :: l) x = a + x * evp l x := by simp [evp]
    change evp (bif and (cutZeros l).isEmpty (Int.beq' a 0) then [] else a :: cutZeros l) x = _
    cases h : and (cutZeros l).isEmpty (Int.beq' a 0) with
    | false => rw [Bool.cond_false, hc, hc, ih]
    | true =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      have h3 : a = 0 := (Int.beq'_eq _ _).mp h2
      rw [List.isEmpty_iff.1 h1] at ih
      rw [Bool.cond_true, hc, ← ih, h3]
      simp [evp]

/-- The form `f` with the column `γ c` in place of the column `c`. The forms of certificates have
zeros at the end of their polynomials, which are left out. -/
def Form.cols (γ : ℕ → ℕ) (f : Form) : Form := f.map fun q => (γ q.1, cutZeros q.2)

theorem Form.cols_sum (γ : ℕ → ℕ) (f : Form) (x : ℝ) (v : ℕ → ℝ) :
    Form.sum (fun l => evp l x) v (Form.cols γ f) = f.sum (fun l => evp l x) fun c => v (γ c) := by
  simp only [Form.sum, Form.cols, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun q _ => by
    simp only [Function.comp_apply, evp_cutZeros])

/-- **The form of a certificate in the columns of the common list tends to zero.** The test is that
the common list has all functions and derivatives of the certificate. -/
theorem Portion.vanishes_cols {S : Fin K → Side} {S' : Fin K' → Side} (h : Portion S N S' N' s)
    {f : Form} (hf : f.Vanishes bad (extVal S N))
    (hc : (f.all fun q => columnIn K N K' N' s q.1) = true) :
    (Form.cols (Passage.grow K K' s) f).Vanishes bad (extVal S' N') := by
  refine hf.congr fun _ _ _ => Filter.Eventually.of_forall fun p => ?_
  change _ = _
  rw [Form.cols_sum]
  exact Solution.sum_congr fun q hq => h.value_eq (List.all_eq_true.1 hc q hq) p.1 p.2

/-- **The stored form `i` tends to zero if it is a combination of forms that tend to zero.** The
stored form has the column `c` in place of the column `τ c`. -/
theorem Bits.of_cmb {V : ℝ → ℝ → ℕ → ℝ} {f : ℕ → Form} {B D M : ℕ} {l : List ℕ} {c : Cmb} (i : ℕ)
    (h : cmbOkAt B D M l (([-1], Form.cols τ (f i)) :: c) = true)
    (hc : ∀ q ∈ c, Form.Vanishes bad V q.2) :
    Bits (fun i => (f i).Vanishes bad (renamed τ V)) (Nat.shiftLeft 1 i) := by
  intro j hj
  have h1 : (1 <<< i).testBit j = true := hj
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_iff] at h1
  subst h1
  refine (Form.Vanishes.of_cmb h hc).congr fun _ _ _ => Filter.Eventually.of_forall fun p => ?_
  change _ = _
  rw [Form.cols_sum]
  rfl

end QED.FourLoop.LoopB.Passage

end

end
