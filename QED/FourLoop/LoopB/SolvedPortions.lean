/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.LabelGrow
public import QED.FourLoop.LoopB.SolvedJoin

/-!
# A solution of relations from several tables

The certificates of the relations can stand in several tables. Each table has its own list `S` of
`K` functions, and derivatives of the first `N` of them. The solution has a common list `S'` of
`K'` functions with derivatives of the first `N'`. The function `i` of a table is the function
`s i` of the common list. A number `s i` that is not below `K'` means that the common list does
not have this function; then no certificate with this function can be used.

* `Portion`: what a table and the common list have to fulfil;
* `Portion.of_labels`: this follows from one test of the labels;
* `matchVia`: the test that a stored form is the form of a certificate in the new columns. It also
  tests that the common list has all functions of the certificate;
* `Bits.of_portion`: **the stored forms of a list of certificates of one table tend to zero.**
-/

@[expose] public section

noncomputable section

namespace QED.FourLoop.LoopB.Passage

open Filter Topology
open QED.Algebra.RowCert QED.FourLoop.Passage QED.FourLoop.Passage.Packed
open QED.FourLoop.LoopB.NumberB

variable {bad : Finset ℝ} {K N K' N' : ℕ} {s τ : ℕ → ℕ}

/-- **A table and the common list**: a function of the table with a number below `K'` is the
function with this number of the common list. -/
structure Portion (S : Fin K → Side) (N : ℕ) (S' : Fin K' → Side) (N' : ℕ) (s : ℕ → ℕ) : Prop where
  le : N ≤ K
  le' : N' ≤ K'
  same : ∀ (i : Fin K) (h : s i < K'), S' ⟨s i, h⟩ = S i

/-- The test of a column of a certificate: its function is in the common list, and if the column is
a derivative, then the common list has this derivative. -/
def columnIn (K N K' N' : ℕ) (s : ℕ → ℕ) (c : ℕ) : Bool :=
  bif Nat.blt c K then Nat.blt (s c) K' else
    and (Nat.blt (Nat.sub c K) N) (Nat.blt (s (Nat.sub c K)) N')

variable {S : Fin K → Side} {S' : Fin K' → Side}

/-- The value of a column of the table is that of its column in the common list. -/
theorem Portion.value_eq (h : Portion S N S' N' s) {c : ℕ} (hc : columnIn K N K' N' s c = true)
    (d x : ℝ) : extVal S N d x c = extVal S' N' d x (Passage.grow K K' s c) := by
  by_cases hk : c < K
  · have h2 : Nat.blt c K = true := Nat.blt_eq.mpr hk
    rw [columnIn, h2, Bool.cond_true] at hc
    have h3 : s c < K' := Nat.blt_eq.mp hc
    have h1 := h.same ⟨c, hk⟩ h3
    rw [Passage.grow, h2, Bool.cond_true, extVal, extVal, dite_eq_left hk, dite_eq_left h3]
    simp only [fam, h1]
  · have h2 : Nat.blt c K = false := Bool.eq_false_iff.2 fun h3 => hk (Nat.blt_eq.mp h3)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    rw [columnIn, h2, Bool.cond_false] at hc
    obtain ⟨h6, h7⟩ := (Bool.and_eq_true _ _).mp hc
    have h6 : K + j - K < N := Nat.blt_eq.mp h6
    have h7 : s (K + j - K) < N' := Nat.blt_eq.mp h7
    rw [Nat.add_sub_cancel_left] at h6 h7
    have h3 : Passage.grow K K' s (K + j) = K' + s j := by
      rw [Passage.grow, h2, Bool.cond_false]
      change K' + s (K + j - K) = _
      rw [Nat.add_sub_cancel_left]
    have h4 := h.same ⟨j, h6.trans_le h.le⟩ (h7.trans_le h.le')
    rw [h3, extVal, extVal, dite_eq_right hk,
      dite_eq_right (not_lt.2 (Nat.le_add_right K' (s j)))]
    simp only [Nat.add_sub_cancel_left]
    rw [dite_eq_left ⟨h6, h6.trans_le h.le⟩, dite_eq_left ⟨h7, h7.trans_le h.le'⟩]
    simp only [h4]

/-- The test of the label `i` of a table: the common list does not have it, or it has the same
label at the place `s i`. -/
def labelIn [NeZero K] [NeZero K'] (L : Fin K → ℕ) (L' : Fin K' → ℕ) (s : ℕ → ℕ)
    (i : ℕ) : Bool :=
  or (Nat.ble K' (s i)) (Nat.beq (L' (Fin.ofNat K' (s i))) (L (Fin.ofNat K i)))

/-- **The test of all labels of a table.** -/
theorem Portion.of_labels [NeZero K] [NeZero K'] {L : Fin K → ℕ} {L' : Fin K' → ℕ}
    (hN : N ≤ K) (hN' : N' ≤ K') (h : allFrom (labelIn L L' s) 0 K = true) :
    Portion (fun j => one (L j)) N (fun j => one (L' j)) N' s := by
  refine ⟨hN, hN', fun i hi => ?_⟩
  have h1 := allFrom_get h i (Nat.zero_le _) (by rw [Nat.zero_add]; exact i.2)
  rcases (Bool.or_eq_true _ _).mp h1 with h2 | h2
  · exact absurd hi (not_lt.2 (Nat.le_of_ble_eq_true h2))
  · have h3 := Nat.eq_of_beq_eq_true h2
    rw [show Fin.ofNat K i = i from Fin.ext (Nat.mod_eq_of_lt i.2),
      show Fin.ofNat K' (s i) = ⟨s i, hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)] at h3
    exact congrArg one h3

/-- **The test that `f` is the form `f₀` of a certificate in new columns.** The entries stand in
the same order. The column `c` of `f` is the column `τ c` of the common list, and the column `c`
of `f₀` is the column `γ c` there; `p` is the test of a column of `f₀`. -/
def matchVia (p : ℕ → Bool) (γ τ : ℕ → ℕ) (f₀ : Form) : Form → Bool :=
  List.rec (motive := fun _ => Form → Bool) (fun f => f.isEmpty)
    (fun q _ ih f => List.rec (motive := fun _ => Bool) false
      (fun r f _ => and (p q.1) (and (Nat.beq (τ r.1) (γ q.1))
        (and (zeroL (addL q.2 (scaleL (-1) r.2))) (ih f)))) f)
    f₀

theorem matchVia_sum {p : ℕ → Bool} {γ : ℕ → ℕ} (x : ℝ) {v v' : ℕ → ℝ}
    (hv : ∀ c, p c = true → v c = v' (γ c)) : ∀ {f₀ f : Form}, matchVia p γ τ f₀ f = true →
    f.sum (fun l => evp l x) (fun c => v' (τ c)) = f₀.sum (fun l => evp l x) v
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h Bool.false_ne_true
  | _ :: _, [], h => absurd h Bool.false_ne_true
  | q :: f₀, r :: f, h => by
    obtain ⟨h0, h⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h2
    have h4 : evp q.2 x + evp (scaleL (-1) r.2) x = 0 := by rw [← evp_addL, evp_of_zeroL h2]
    have h5 := matchVia_sum x hv (show matchVia p γ τ f₀ f = true from h3)
    simp only [Form.sum] at h5
    simp only [Form.sum, List.map_cons, List.sum_cons, h5, Nat.eq_of_beq_eq_true h1, hv _ h0]
    rw [evp_scaleL] at h4
    push_cast at h4
    linear_combination -v' (γ q.1) * h4

/-- **The test of a list of certificates of one table**: with its number `i` each one is the stored
form `f i`. -/
def matchPortion (K N K' N' : ℕ) (s τ : ℕ → ℕ) (f : ℕ → Form) (l : List (ℕ × Form)) : Bool :=
  l.all fun q => matchVia (columnIn K N K' N' s) (Passage.grow K K' s) τ q.2 (f q.1)

theorem Bits.of_portion_forms (hs : Portion S N S' N' s) {f : ℕ → Form} :
    ∀ {l : List (ℕ × Form)}, matchPortion K N K' N' s τ f l = true →
      RowsVanish bad (extVal S N) l →
      Bits (fun i => (f i).Vanishes bad (renamed τ (extVal S' N'))) (bitsOf l)
  | [], _, _ => fun i hi => absurd hi (by rw [show bitsOf [] = 0 from rfl, Nat.zero_testBit]; simp)
  | q :: l, h, h' => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    refine Bits.or (fun i hi => ?_) (Bits.of_portion_forms hs h2 h'.2)
    have h3 : (1 <<< q.1).testBit i = true := hi
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_iff] at h3
    subst h3
    exact h'.1.congr fun _ _ _ => Eventually.of_forall fun u =>
      (matchVia_sum u.2 (fun _ hc => hs.value_eq hc u.1 u.2) h1).symm

/-- **The stored forms of a list of certificates of one table tend to zero**; `M` has the bits of
their numbers. -/
theorem Bits.of_portion (hs : Portion S N S' N' s) {f : ℕ → Form} {M : ℕ} (l : List (ℕ × Form))
    (h : (Nat.beq (bitsOf l) M && matchPortion K N K' N' s τ f l) = true)
    (h' : RowsVanish bad (extVal S N) l) :
    Bits (fun i => (f i).Vanishes bad (renamed τ (extVal S' N'))) M := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact Nat.eq_of_beq_eq_true h1 ▸ Bits.of_portion_forms hs h2 h'

end QED.FourLoop.LoopB.Passage

end
