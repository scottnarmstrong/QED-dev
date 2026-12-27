/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.InnerValue
public import QED.FourLoop.SetOneD.Num.InnerTerms
public import QED.FourLoop.SetOneD.Num.InnerSymmetry
public import QED.FourLoop.SetOneD.InnerGroups
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The subtraction terms in which every inner loop contains one photon, in the dimension `d`

These are 16 of the 33 subtraction terms of the eight tables, `singleTerms`: 12 with one inner loop
and 4 with two inner loops. A vertex with one photon `u` contributes `waveOne d` times
`photon d u = exp (-u) * power d u`. A self-energy contributes `markOne d` times this factor in
front of the loop with a mass insertion in its place, and `-waveOne d` times this factor in front of
the loop without the insertion. In the sum over the classes the loops without insertion cancel.

* `single_integrable`: the pieces of the 16 terms are integrable over the electron lines;
* `single_sum`: their sum is given by loops with one photon and one mass insertion and by loops
  without photon.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.FourLoop.Nested QED.WickModel
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Num.Inner

open QED.FourLoop.QuenchedLoop.Electron (Valued LineDeriv merged merged_integral only classTable
  classCount singleTerms bothTerms)

noncomputable section

/-- The factor of an inner loop with one photon, with the exponential of the photon. -/
def photon (d u : ℝ) : ℝ := Real.exp (-u) * power d u

/-- The terms with the numbers `P` are integrable over the electron parameters. -/
def GroupIntegrable (d : ℝ) (P : Fin 8 → List ℕ) : Prop :=
  ∀ i, ∀ k ∈ P i, ∀ t ∈ quadrant, ∀ s, 0 < s →
    IntegrableOn (fun α => piece d (only (classTable i) k) s (t, α)) (posT 6)

/-- The sum of the integrals of the terms with the numbers `P`, with the multiplicities of the
classes and both orders of the photons. -/
def groupSum (d : ℝ) (P : Fin 8 → List ℕ) (t : ℝ × ℝ) (s : ℝ) : ℝ :=
  ∑ i, (classCount i : ℝ) * ((P i).map fun k =>
    pieceInt d (only (classTable i) k) t s + pieceInt d (only (classTable i) k) t.swap s).sum

local notation "e" => Letter.leg (n := 1)
local notation "a'" => Letter.light (n := 1) 0
local notation "x" => Letter.mass (n := 1)
local notation "e₀" => Letter.leg (n := 0)
local notation "x₀" => Letter.mass (n := 0)

/-! ### Derivatives in the parameters of the lines -/

section Lines

variable {d : ℝ} (h0 : 0 < d) (h4 : d ≤ 4)

include h0 h4

/-- The loops with one photon and no insertion. -/
theorem photon_line {l : List (Letter 1)} (hl : l ∈ [[e, a', a'], [a', e, a'], [a', a', e]])
    {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (j : Fin 4) :
    LineDeriv j (loopPart d l (traceTable l) ![b] s)
      (loopPart d l (cutTable (Fin.castLE (by norm_num) j) (traceTable l)) ![b] s) :=
  loopPart_lineDeriv l h0 h4 le_rfl (by norm_num) (by norm_num) (low_plain_two l hl)
    (fun i => by fin_cases i; exact hb) hs j

/-- The loops with one insertion and no photon. -/
theorem single_line {l : List (Letter 0)} (hl : l ∈ loopWords 0 1) {s : ℝ} (hs : 0 < s)
    (j : Fin 3) : LineDeriv j (loopPart d l (traceTable l) ![] s)
      (loopPart d l (cutTable (Fin.castLE (by norm_num) j) (traceTable l)) ![] s) :=
  loopPart_lineDeriv l h0 h4 (by norm_num) (by norm_num) (by norm_num) (low_mass_none l hl)
    (fun i => i.elim0) hs j

/-- The loop without photons and insertions. -/
theorem none_line {s : ℝ} (hs : 0 < s) (j : Fin 2) :
    LineDeriv j (loopPart d [e₀] (traceTable [e₀]) ![] s)
      (loopPart d [e₀] (cutTable (Fin.castLE (by norm_num) j) (traceTable [e₀])) ![] s) :=
  loopPart_lineDeriv [e₀] h0 h4 (by norm_num) le_rfl (by norm_num)
    (fun r hr => ⟨(low_plain_none r hr).1.trans one_le_two, (low_plain_none r hr).2⟩)
    (fun i => i.elim0) hs j

/-- The second derivative of the loop without photons and insertions, with a parameter added to each
of the two lines, in 4 lines. -/
theorem none_twice {s : ℝ} (hs : 0 < s) (i j : Fin 2) (n k : Fin 3) (n' : Fin 4)
    (hk : k.succAbove i = n) :
    Valued (fun β : Fin 4 → ℝ => loopPart d [e₀] (cutTable (Fin.castLE (by norm_num) i)
      (cutTable (Fin.castLE (by norm_num) j) (traceTable [e₀]))) ![] s
        (merged k j (merged n' n β))) (wordInt d 2 [e₀] ![] s) := by
  subst hk
  have h := ((none_line h0 h4 hs j).merged (loopPart_twice_deriv [e₀] (by norm_num) le_rfl
    (by norm_num) low_plain_none (fun i => i.elim0) i j) (loopPart_twice [e₀] h0 h4 (by norm_num)
      le_rfl (by norm_num) low_plain_none (fun i => i.elim0) hs i j) k).valued n'
  exact h.value (by rw [(merged_integral (none_line h0 h4 hs j) k).2, neg_neg])

theorem mass_valued {l : List (Letter 1)} (hl : l ∈ loopWords 1 1) {b s : ℝ} (hb : 0 < b)
    (hs : 0 < s) : Valued (loopPart (m := 5) d l (traceTable l) ![b] s) (wordInt d 5 l ![b] s) :=
  .of_integrable (loopPart_fits l h0 h4 le_rfl (by norm_num) (by norm_num) (low_mass_photon l hl)
    (fun i => by fin_cases i; exact hb) hs)

theorem mass_valued_two {l : List (Letter 0)} (hl : l ∈ loopWords 0 2) {s : ℝ} (hs : 0 < s) :
    Valued (loopPart (m := 4) d l (traceTable l) ![] s) (wordInt d 4 l ![] s) :=
  .of_integrable (loopPart_fits l h0 h4 (by norm_num) (by norm_num) (by norm_num)
    (low_mass_double l hl) (fun i => i.elim0) hs)

end Lines

variable {S : Data} {k : ℕ} {T : Term} {t : ℝ × ℝ} {d s u b : ℝ}

/-! ### One inner loop -/

/-- **A self-energy with the photon `u` in the line `a`.** The other lines are `c`, and the lines
`c k` and `c (k.succAbove j)` on its two sides are one line of the word `w` without insertion. -/
theorem self_piece (h : TermForm d S k T) (ht : t ∈ quadrant) (hs : 0 < s) (h2 : 2 < d) (h4 : d ≤ 4)
    (hu : 0 < u) (hb : 0 < b)
    {l w : List (Letter 1)} (hl : l ∈ loopWords 1 1) {j : Fin 4} {J : Fin 9}
    (hw : LineDeriv j (loopPart d w (traceTable w) ![b] s)
      (loopPart d w (cutTable J (traceTable w)) ![b] s))
    (a : Fin 6) (c : Fin 5 → Fin 6) (hc : Function.Bijective (Sum.elim ![a] c)) (i : Fin 5)
    (hi : T.inside t.1 t.2 = u)
    (hv : ∀ α, ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part d s).sum =
      markWeight d u (α a) * loopPart d l (traceTable l) ![b] s (fun q => α (c q)) +
        waveWeight d u (α a) * loopPart d w (cutTable J (traceTable w)) ![b] s
          (merged i j fun q => α (c q))) :
    IntegrableOn (fun α => piece d (only S k) s (t, α)) (posT 6) ∧
      pieceInt d (only S k) t s =
        photon d u * (markOne d * wordInt d 5 l ![b] s - waveOne d * wordInt d 4 w ![b] s) / s := by
  have h1 := term_valued h ht hs ((((mass_valued (by linarith) h4 hl hb hs).markD h2 hu a c hc fun _
      => rfl).add
    ((hw.valued i).waveD h2 hu a c hc fun _ => rfl)).congr hv)
  rw [hi] at h1
  exact ⟨h1.1, by rw [h1.2]; simp only [photon]; ring⟩

/-- **A vertex with the photon `u` between the lines `a` and `a₁`.** -/
theorem vertex_piece (h : TermForm d S k T) (ht : t ∈ quadrant) (hs : 0 < s) (h2 : 2 < d)
    (hu : 0 < u)
    {w : List (Letter 1)} (hw : IntegrableOn (loopPart d w (traceTable w) ![b] s) (posT 4))
    (a a₁ : Fin 6) (c : Fin 4 → Fin 6) (hc : Function.Bijective (Sum.elim ![a, a₁] c))
    (hi : T.inside t.1 t.2 = u)
    (hv : ∀ α, ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part d s).sum =
      vertexWeight d u (α a + α a₁) * loopPart d w (traceTable w) ![b] s fun q => α (c q)) :
    IntegrableOn (fun α => piece d (only S k) s (t, α)) (posT 6) ∧
      pieceInt d (only S k) t s = photon d u * (waveOne d * wordInt d 4 w ![b] s) / s := by
  have h1 := term_valued h ht hs
    (((Valued.of_integrable hw).vertexD h2 hu a a₁ c hc fun _ => rfl).congr hv)
  rw [hi] at h1
  exact ⟨h1.1, by rw [h1.2]; simp only [photon]; ring⟩

theorem lines_eq {n m : ℕ} (l : List (Letter n)) (T : Pairs) (t : Fin n → ℝ) (s : ℝ)
    {β γ : Fin m → ℝ} (h : ∀ i, β i = γ i) : loopPart d l T t s β = loopPart d l T t s γ := by
  rw [funext h]

variable (hT : TermForms d) (ht : t ∈ quadrant) (hs : 0 < s) (h2 : 2 < d) (h4 : d ≤ 4)

include hT ht hs h2 h4

theorem term_001122_1 :
    IntegrableOn (fun α => piece d (only (classTable 0) 1) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 0) 1) t s =
      photon d t.1 * (markOne d * wordInt d 5 [e, x, a', a'] ![t.2] s -
          waveOne d * wordInt d 4 [e, a', a'] ![t.2] s) / s :=
  self_piece (hT 0 0 (Nat.le_of_ble_eq_true rfl)) ht hs h2 h4 ht.1 ht.2 (l := [e, x, a', a'])
      (by decide)
    (photon_line (by linarith) h4 (l := [e, a', a']) (by simp) ht.2 hs 1)
    2 ![0, 1, 3, 4, 5] (by decide) 2 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_001122_2 :
    IntegrableOn (fun α => piece d (only (classTable 0) 2) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 0) 2) t s =
      photon d t.2 * (markOne d * wordInt d 5 [e, a', a', x] ![t.1] s -
          waveOne d * wordInt d 4 [e, a', a'] ![t.1] s) / s :=
  self_piece (hT 0 1 (Nat.le_of_ble_eq_true rfl)) ht hs h2 h4 ht.2 ht.1 (l := [e, a', a', x])
      (by decide)
    (photon_line (by linarith) h4 (l := [e, a', a']) (by simp) ht.1 hs 3)
    4 ![0, 1, 2, 3, 5] (by decide) 4 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_001212_1 :
    IntegrableOn (fun α => piece d (only (classTable 1) 1) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 1) 1) t s =
      photon d t.1 * (waveOne d *
        wordInt d 4 [e, a', a'] ![t.2] s) / s :=
  vertex_piece (hT 1 0 (Nat.le_of_ble_eq_true rfl)) ht hs h2 ht.1
    (photon_line (by linarith) h4 (l := [e, a', a']) (by simp) ht.2 hs 0).int
    2 3 ![0, 1, 4, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_001212_3 :
    IntegrableOn (fun α => piece d (only (classTable 1) 3) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 1) 3) t s =
      photon d t.2 * (waveOne d *
        wordInt d 4 [e, a', a'] ![t.1] s) / s :=
  vertex_piece (hT 1 2 (Nat.le_of_ble_eq_true rfl)) ht hs h2 ht.2
    (photon_line (by linarith) h4 (l := [e, a', a']) (by simp) ht.1 hs 0).int
    3 4 ![0, 1, 2, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_001221_2 :
    IntegrableOn (fun α => piece d (only (classTable 2) 2) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 2) 2) t s =
      photon d t.2 * (markOne d * wordInt d 5 [e, a', x, a'] ![t.1] s -
          waveOne d * wordInt d 4 [e, a', a'] ![t.1] s) / s :=
  self_piece (hT 2 1 (Nat.le_of_ble_eq_true rfl)) ht hs h2 h4 ht.2 ht.1 (l := [e, a', x, a'])
      (by decide)
    (photon_line (by linarith) h4 (l := [e, a', a']) (by simp) ht.1 hs 2)
    3 ![0, 1, 2, 4, 5] (by decide) 3 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_010122_1 :
    IntegrableOn (fun α => piece d (only (classTable 3) 1) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 3) 1) t s =
      photon d t.1 * (waveOne d *
        wordInt d 4 [e, a', a'] ![t.2] s) / s :=
  vertex_piece (hT 3 0 (Nat.le_of_ble_eq_true rfl)) ht hs h2 ht.1
    (photon_line (by linarith) h4 (l := [e, a', a']) (by simp) ht.2 hs 0).int
    1 2 ![0, 3, 4, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_010122_3 :
    IntegrableOn (fun α => piece d (only (classTable 3) 3) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 3) 3) t s =
      photon d t.2 * (markOne d * wordInt d 5 [a', e, a', x] ![t.1] s -
          waveOne d * wordInt d 4 [a', e, a'] ![t.1] s) / s :=
  self_piece (hT 3 2 (Nat.le_of_ble_eq_true rfl)) ht hs h2 h4 ht.2 ht.1 (l := [a', e, a', x])
      (by decide)
    (photon_line (by linarith) h4 (l := [a', e, a']) (by simp) ht.1 hs 3)
    4 ![0, 1, 2, 3, 5] (by decide) 4 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_010212_2 :
    IntegrableOn (fun α => piece d (only (classTable 4) 2) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 4) 2) t s =
      photon d t.2 * (waveOne d *
        wordInt d 4 [a', e, a'] ![t.1] s) / s :=
  vertex_piece (hT 4 1 (Nat.le_of_ble_eq_true rfl)) ht hs h2 ht.2
    (photon_line (by linarith) h4 (l := [a', e, a']) (by simp) ht.1 hs 0).int
    3 4 ![0, 1, 2, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_011022_1 :
    IntegrableOn (fun α => piece d (only (classTable 5) 1) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 5) 1) t s =
      photon d t.1 * (markOne d * wordInt d 5 [x, e, a', a'] ![t.2] s -
          waveOne d * wordInt d 4 [e, a', a'] ![t.2] s) / s :=
  self_piece (hT 5 0 (Nat.le_of_ble_eq_true rfl)) ht hs h2 h4 ht.1 ht.2 (l := [x, e, a', a'])
      (by decide)
    (photon_line (by linarith) h4 (l := [e, a', a']) (by simp) ht.2 hs 0)
    1 ![0, 2, 3, 4, 5] (by decide) 1 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_011022_2 :
    IntegrableOn (fun α => piece d (only (classTable 5) 2) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 5) 2) t s =
      photon d t.2 * (markOne d * wordInt d 5 [a', a', e, x] ![t.1] s -
          waveOne d * wordInt d 4 [a', a', e] ![t.1] s) / s :=
  self_piece (hT 5 1 (Nat.le_of_ble_eq_true rfl)) ht hs h2 h4 ht.2 ht.1 (l := [a', a', e, x])
      (by decide)
    (photon_line (by linarith) h4 (l := [a', a', e]) (by simp) ht.1 hs 3)
    4 ![0, 1, 2, 3, 5] (by decide) 4 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_012021_2 :
    IntegrableOn (fun α => piece d (only (classTable 7) 2) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 7) 2) t s =
      photon d t.2 * (waveOne d *
        wordInt d 4 [a', e, a'] ![t.1] s) / s :=
  vertex_piece (hT 7 1 (Nat.le_of_ble_eq_true rfl)) ht hs h2 ht.2
    (photon_line (by linarith) h4 (l := [a', e, a']) (by simp) ht.1 hs 0).int
    2 3 ![0, 1, 4, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_012021_4 :
    IntegrableOn (fun α => piece d (only (classTable 7) 4) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 7) 4) t s =
      photon d t.1 * (waveOne d *
        wordInt d 4 [a', e, a'] ![t.2] s) / s :=
  vertex_piece (hT 7 3 (Nat.le_of_ble_eq_true rfl)) ht hs h2 ht.1
    (photon_line (by linarith) h4 (l := [a', e, a']) (by simp) ht.2 hs 0).int
    5 0 ![1, 2, 3, 4] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

/-! ### Two inner loops -/

omit hT h4 in
/-- **Two self-energies**, with the photon `t.1` in the line `a` and the photon `t.2` in the line
`c b` of the other lines `c`. -/
theorem self_self_piece {S : Data} {k : ℕ} {T : Term} (h : TermForm d S k T)
    {F₁ F₂ F₃ F₄ : (Fin 4 → ℝ) → ℝ} {v₁ v₂ v₃ v₄ : ℝ} (h₁ : Valued F₁ v₁) (h₂ : Valued F₂ v₂)
    (h₃ : Valued F₃ v₃) (h₄ : Valued F₄ v₄) (a : Fin 6) (c : Fin 5 → Fin 6)
    (hc : Function.Bijective (Sum.elim ![a] c)) (b : Fin 5) (c' : Fin 4 → Fin 5)
    (hd : Function.Bijective (Sum.elim ![b] c')) (hi : T.inside t.1 t.2 = t.1 + t.2)
    (hv : ∀ α, let β := fun q => α (c (c' q))
      ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part d s).sum =
        markWeight d t.1 (α a) * markWeight d t.2 (α (c b)) * F₁ β +
          (markWeight d t.1 (α a) * waveWeight d t.2 (α (c b)) * F₂ β +
            (waveWeight d t.1 (α a) * markWeight d t.2 (α (c b)) * F₃ β +
              waveWeight d t.1 (α a) * waveWeight d t.2 (α (c b)) * F₄ β))) :
    IntegrableOn (fun α => piece d (only S k) s (t, α)) (posT 6) ∧
      pieceInt d (only S k) t s = photon d t.1 * photon d t.2 *
        (markOne d ^ 2 * v₁ + markOne d * waveOne d * (v₂ + v₃) + waveOne d ^ 2 * v₄) / s := by
  have g₁ := (h₁.markD h2 ht.2 b c' hd fun _ => rfl).markD h2 ht.1 a c hc fun _ => rfl
  have g₂ := (h₂.waveD h2 ht.2 b c' hd fun _ => rfl).markD h2 ht.1 a c hc fun _ => rfl
  have g₃ := (h₃.markD h2 ht.2 b c' hd fun _ => rfl).waveD h2 ht.1 a c hc fun _ => rfl
  have g₄ := (h₄.waveD h2 ht.2 b c' hd fun _ => rfl).waveD h2 ht.1 a c hc fun _ => rfl
  have h1 := term_valued h ht hs ((g₁.add (g₂.add (g₃.add g₄))).congr fun α => by
    rw [hv α]
    simp only [mul_assoc])
  rw [hi, neg_add, Real.exp_add] at h1
  exact ⟨h1.1, by rw [h1.2]; simp only [photon]; ring⟩

theorem term_001122_3 :
    IntegrableOn (fun α => piece d (only (classTable 0) 3) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 0) 3) t s =
      photon d t.1 * photon d t.2 * (markOne d ^ 2 * wordInt d 4 [e₀, x₀, x₀] ![] s -
        2 * markOne d * waveOne d * wordInt d 3 [e₀, x₀] ![] s +
          waveOne d ^ 2 * wordInt d 2 [e₀] ![] s) / s := by
  have h := self_self_piece ht hs h2 (hT 0 2 (Nat.le_of_ble_eq_true rfl))
    (mass_valued_two (by linarith) h4 (l := [e₀, x₀, x₀]) (by decide) hs)
    ((single_line (by linarith) h4 (l := [e₀, x₀]) (by decide) hs 2).valued 3)
    ((single_line (by linarith) h4 (l := [e₀, x₀]) (by decide) hs 1).valued 2)
    (none_twice (by linarith) h4 hs 1 1 1 2 2 rfl) 2 ![0, 1, 3, 4, 5] (by decide) 3
        ![0, 1, 2, 4]
    (by decide) rfl fun α => by
      change _ + (_ + (_ + (_ + 0))) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by
            fin_cases q <;> simp [merged, Fin.succAbove]))
          (congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by
              fin_cases q <;> simp [merged, Fin.succAbove]))
            (congrArg _ (lines_eq _ _ _ _ fun q => by
              fin_cases q <;> simp [merged, Fin.succAbove, add_assoc]))))
  exact ⟨h.1, by rw [h.2]; ring⟩

theorem term_011022_3 :
    IntegrableOn (fun α => piece d (only (classTable 5) 3) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 5) 3) t s =
      photon d t.1 * photon d t.2 * (markOne d ^ 2 * wordInt d 4 [x₀, e₀, x₀] ![] s -
        markOne d * waveOne d * (wordInt d 3 [x₀, e₀] ![] s + wordInt d 3 [e₀, x₀] ![] s) +
          waveOne d ^ 2 * wordInt d 2 [e₀] ![] s) / s := by
  have h := self_self_piece ht hs h2 (hT 5 2 (Nat.le_of_ble_eq_true rfl))
    (mass_valued_two (by linarith) h4 (l := [x₀, e₀, x₀]) (by decide) hs)
    ((single_line (by linarith) h4 (l := [x₀, e₀]) (by decide) hs 2).valued 3)
    ((single_line (by linarith) h4 (l := [e₀, x₀]) (by decide) hs 0).valued 1)
    (none_twice (by linarith) h4 hs 0 1 0 2 1 rfl) 1 ![0, 2, 3, 4, 5] (by decide) 3
        ![0, 1, 2, 4]
    (by decide) rfl fun α => by
      change _ + (_ + (_ + (_ + 0))) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by
            fin_cases q <;> simp [merged, Fin.succAbove]))
          (congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by
              fin_cases q <;> simp [merged, Fin.succAbove]))
            (congrArg _ (lines_eq _ _ _ _ fun q => by
              fin_cases q <;> simp [merged, Fin.succAbove]))))
  exact ⟨h.1, by rw [h.2]; ring⟩

theorem term_010122_4 :
    IntegrableOn (fun α => piece d (only (classTable 3) 4) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 3) 4) t s =
      photon d t.1 * photon d t.2 * (markOne d * waveOne d * wordInt d 3 [e₀, x₀] ![] s -
        waveOne d ^ 2 * wordInt d 2 [e₀] ![] s) / s := by
  have g₁ := ((Valued.of_integrable (single_line (by linarith) h4 (l := [e₀, x₀])
      (by decide) hs
      0).int).markD
    (N := 4) h2 ht.2 2 ![0, 1, 3] (by decide) fun _ => rfl).vertexD (N := 6) h2 ht.1
        1 2
        ![0, 3, 4, 5]
      (by decide) fun _ => rfl
  have g₂ := (((none_line (by linarith) h4 hs 1).valued 2).waveD (N := 4) h2 ht.2 2 ![0, 1, 3]
      (by decide)
    fun _ => rfl).vertexD (N := 6) h2 ht.1 1 2 ![0, 3, 4, 5] (by decide) fun _ =>
        rfl
  have h1 := term_valued (hT 3 3 (Nat.le_of_ble_eq_true rfl)) ht hs ((g₁.add g₂).congr fun α => by
    change _ + (_ + 0) = _
    rw [add_zero]
    simp only [← mul_assoc]
    exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
      (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove])))
  change _ ∧ _ = Real.exp (-(t.1 + t.2)) * _ / s at h1
  rw [neg_add, Real.exp_add] at h1
  exact ⟨h1.1, by rw [h1.2]; simp only [photon]; ring⟩

theorem term_012021_6 :
    IntegrableOn (fun α => piece d (only (classTable 7) 6) s (t, α)) (posT 6) ∧
    pieceInt d (only (classTable 7) 6) t s =
      photon d t.1 * photon d t.2 * (waveOne d ^ 2 * wordInt d 2 [e₀] ![] s) / s := by
  have g := ((Valued.of_integrable (none_line (by linarith) h4 hs 0).int).vertexD (N := 4) h2 ht.1 3
      0 ![1, 2]
    (by decide) fun _ => rfl).vertexD (N := 6) h2 ht.2 2 3 ![0, 1, 4, 5] (by decide)
        fun _ => rfl
  have h1 := term_valued (hT 7 5 (Nat.le_of_ble_eq_true rfl)) ht hs (g.congr fun α => by
    change _ + 0 = _
    rw [add_zero]
    simp only [← mul_assoc]
    exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
  change _ ∧ _ = Real.exp (-(t.1 + t.2)) * _ / s at h1
  rw [neg_add, Real.exp_add] at h1
  exact ⟨h1.1, by rw [h1.2]; simp only [photon]; ring⟩

/-! ### The sum -/

omit ht hs in
/-- **The pieces of the 16 terms are integrable** over the electron parameters. -/
theorem single_integrable : GroupIntegrable d singleTerms := by
  intro i k hk t ht s hs
  fin_cases i <;> simp [singleTerms] at hk
  · rcases hk with rfl | rfl | rfl
    exacts [(term_001122_1 hT ht hs h2 h4).1, (term_001122_2 hT ht hs h2 h4).1,
      (term_001122_3 hT ht hs h2 h4).1]
  · rcases hk with rfl | rfl
    exacts [(term_001212_1 hT ht hs h2 h4).1, (term_001212_3 hT ht hs h2 h4).1]
  · subst hk
    exact (term_001221_2 hT ht hs h2 h4).1
  · rcases hk with rfl | rfl | rfl
    exacts [(term_010122_1 hT ht hs h2 h4).1, (term_010122_3 hT ht hs h2 h4).1,
      (term_010122_4 hT ht hs h2 h4).1]
  · subst hk
    exact (term_010212_2 hT ht hs h2 h4).1
  · rcases hk with rfl | rfl | rfl
    exacts [(term_011022_1 hT ht hs h2 h4).1, (term_011022_2 hT ht hs h2 h4).1,
      (term_011022_3 hT ht hs h2 h4).1]
  · rcases hk with rfl | rfl | rfl
    exacts [(term_012021_2 hT ht hs h2 h4).1, (term_012021_4 hT ht hs h2 h4).1,
      (term_012021_6 hT ht hs h2 h4).1]

omit ht hs in
/-- **The sum of the 16 subtraction terms in which every inner loop contains one photon.** The last
summand comes from the terms with two inner loops: in one the mass insertion, in the other the
derivative of the remaining loop. -/
theorem single_sum : ∀ t ∈ quadrant, ∀ s, 0 < s → groupSum d singleTerms t s =
    markOne d * (photon d t.1 * ∑ l ∈ loopWords 1 1, wordInt d 5 l ![t.2] s +
        photon d t.2 * ∑ l ∈ loopWords 1 1, wordInt d 5 l ![t.1] s) / s +
      photon d t.1 * photon d t.2 * (2 * markOne d ^ 2 * (2 * wordInt d 4 [e₀, x₀, x₀] ![] s +
        wordInt d 4 [x₀, e₀, x₀] ![] s) -
          4 * markOne d * waveOne d * wordInt d 3 [e₀, x₀] ![] s) / s := by
  intro t ht s hs
  have ht' : t.swap ∈ quadrant := ⟨ht.2, ht.1⟩
  have p₁ := plain_turn ht.1 d s
  have p₂ := plain_turn ht.2 d s
  have m₁ := mass_turn d s
  rw [onePart_classes ht.1, onePart_classes ht.2]
  simp only [groupSum, Fin.sum_univ_succ, Fin.sum_univ_zero, classCount, singleTerms]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.cons_val_one]
  simp
  rw [(term_001122_1 hT ht hs h2 h4).2, (term_001122_1 hT ht' hs h2 h4).2,
      (term_001122_2 hT ht hs h2 h4).2,
    (term_001122_2 hT ht' hs h2 h4).2, (term_001122_3 hT ht hs h2 h4).2,
        (term_001122_3 hT ht' hs h2 h4).2,
    (term_001212_1 hT ht hs h2 h4).2, (term_001212_1 hT ht' hs h2 h4).2,
        (term_001212_3 hT ht hs h2 h4).2,
    (term_001212_3 hT ht' hs h2 h4).2, (term_001221_2 hT ht hs h2 h4).2,
        (term_001221_2 hT ht' hs h2 h4).2,
    (term_010122_1 hT ht hs h2 h4).2, (term_010122_1 hT ht' hs h2 h4).2,
        (term_010122_3 hT ht hs h2 h4).2,
    (term_010122_3 hT ht' hs h2 h4).2, (term_010122_4 hT ht hs h2 h4).2,
        (term_010122_4 hT ht' hs h2 h4).2,
    (term_010212_2 hT ht hs h2 h4).2, (term_010212_2 hT ht' hs h2 h4).2,
        (term_011022_1 hT ht hs h2 h4).2,
    (term_011022_1 hT ht' hs h2 h4).2, (term_011022_2 hT ht hs h2 h4).2,
        (term_011022_2 hT ht' hs h2 h4).2,
    (term_011022_3 hT ht hs h2 h4).2, (term_011022_3 hT ht' hs h2 h4).2,
        (term_012021_2 hT ht hs h2 h4).2,
    (term_012021_2 hT ht' hs h2 h4).2, (term_012021_4 hT ht hs h2 h4).2,
        (term_012021_4 hT ht' hs h2 h4).2,
    (term_012021_6 hT ht hs h2 h4).2, (term_012021_6 hT ht' hs h2 h4).2]
  simp only [Prod.fst_swap, Prod.snd_swap, m₁, p₁, p₂]
  ring

end

end QED.FourLoop.QuenchedLoop.Num.Inner
end
