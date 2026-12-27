/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.InnerValue
public import QED.FourLoop.SetOneD.InnerClasses
public import QED.FourLoop.SetOneD.InnerGroups
public import QED.FourLoop.SetOneD.InnerLineDeriv
public import QED.FourLoop.SetOneD.CopyOne
import QED.FourLoop.SetOneD.InnerSymmetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The subtraction terms in which every inner loop contains one photon

These are 16 of the 33 subtraction terms of the eight tables, `singleTerms`: 12 with one inner loop
and 4 with two inner loops. A vertex with one photon `u` contributes the factor `exp (-u) / u`. A
self-energy contributes `-3` times this factor in front of the loop with a mass insertion in its
place, and `-1` times this factor in front of the loop without the insertion. In the sum over the
classes the loops without insertion cancel.

* `single_integrable`: the pieces of the 16 terms are integrable;
* `single_sum`: their sum consists of the products of `Copies.singular` with the loops with
  fewer photons, and of a part of `Copies.singularTwo`.
-/

@[expose] public section

open MeasureTheory Set QED.ThreeLoopE.ThmR QED.FourLoop.Nested QED.WickModel
open QED.ChainProof.SetEThree (posT measurableSet_posT)

namespace QED.FourLoop.QuenchedLoop.Electron

noncomputable section

local notation "e" => Letter.leg (n := 1)
local notation "a'" => Letter.light (n := 1) 0
local notation "x" => Letter.mass (n := 1)
local notation "e₀" => Letter.leg (n := 0)
local notation "x₀" => Letter.mass (n := 0)

/-- The integral of the loop of a word with mass insertions, in `m` lines. -/
abbrev massInt {n : ℕ} (m : ℕ) (l : List (Letter n)) (t : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∫ α in posT m, loopPart l (massTable l) t s α

/-- The integral of the loop of a word without mass insertion, in `m` lines. -/
abbrev plainInt {n : ℕ} (m : ℕ) (l : List (Letter n)) (t : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∫ α in posT m, loopPart l (plainTable l) t s α

/-! ### Derivatives in the parameters of the lines -/

/-- The loops with one photon and no insertion. -/
theorem photon_line {l : List (Letter 1)} (hl : l ∈ [[e, a', a'], [a', e, a'], [a', a', e]])
    {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (j : Fin 4) : LineDeriv j (loopPart l (plainTable l) ![b] s)
      (loopPart l (cutTable (Fin.castLE (by norm_num) j) (plainTable l)) ![b] s) :=
  loopPart_lineDeriv l le_rfl (by norm_num) (by norm_num) (fits_plain_two l hl)
    (fun i => by fin_cases i; exact hb) hs j

/-- The loops with one insertion and no photon. -/
theorem single_line {l : List (Letter 0)} (hl : l ∈ loopWords 0 1) {s : ℝ} (hs : 0 < s)
    (j : Fin 3) : LineDeriv j (loopPart l (massTable l) ![] s)
      (loopPart l (cutTable (Fin.castLE (by norm_num) j) (massTable l)) ![] s) :=
  loopPart_lineDeriv l (by norm_num) (by norm_num) (by norm_num) (fits_mass_none l hl)
    (fun i => i.elim0) hs j

/-- The loop without photons and insertions. -/
theorem none_line {s : ℝ} (hs : 0 < s) (j : Fin 2) :
    LineDeriv j (loopPart [e₀] (plainTable [e₀]) ![] s)
      (loopPart [e₀] (cutTable (Fin.castLE (by norm_num) j) (plainTable [e₀])) ![] s) :=
  loopPart_lineDeriv [e₀] (by norm_num) le_rfl (by norm_num)
    (fun r hr => ⟨(fits_plain_none r hr).1.trans one_le_two, (fits_plain_none r hr).2⟩)
    (fun i => i.elim0) hs j

/-- The second derivative of the loop without photons and insertions, with a parameter added to each
of the two lines, in 4 lines. -/
theorem none_twice {s : ℝ} (hs : 0 < s) (i j : Fin 2) (n k : Fin 3) (n' : Fin 4)
    (hk : k.succAbove i = n) :
    Valued (fun β : Fin 4 → ℝ => loopPart [e₀] (cutTable (Fin.castLE (by norm_num) i)
      (cutTable (Fin.castLE (by norm_num) j) (plainTable [e₀]))) ![] s
        (merged k j (merged n' n β))) (plainInt 2 [e₀] ![] s) := by
  subst hk
  have h := ((none_line hs j).merged (loopPart_twice_deriv [e₀] (by norm_num) le_rfl (by norm_num)
    fits_plain_none (fun i => i.elim0) i j) (loopPart_twice [e₀] (by norm_num) le_rfl (by norm_num)
      fits_plain_none (fun i => i.elim0) hs i j) k).valued n'
  exact h.value (by rw [(merged_integral (none_line hs j) k).2, neg_neg])

variable {S : Data} {k : ℕ} {T : Term} {t : ℝ × ℝ} {s u b : ℝ}

theorem mass_valued {l : List (Letter 1)} (hl : l ∈ loopWords 1 1) (hb : 0 < b) (hs : 0 < s) :
    Valued (loopPart (m := 5) l (massTable l) ![b] s) (massInt 5 l ![b] s) := by
  have h := Copies.word_integrable hl hb hs
  simp only [mass_loopPart] at h
  exact .of_integrable h

theorem mass_valued_two {l : List (Letter 0)} (hl : l ∈ loopWords 0 2) (hs : 0 < s) :
    Valued (loopPart (m := 4) l (massTable l) ![] s) (massInt 4 l ![] s) := by
  have h := Copies.noneRest_integrable 2 (.inr rfl) l hl s hs.le
  simp only [mass_loopPart] at h
  exact .of_integrable h

/-! ### One inner loop -/

/-- **A self-energy with the photon `u` in the line `a`.** The other lines are `c`, and the lines
`c k` and `c (k.succAbove j)` on its two sides are one line of the word `w` without insertion. -/
theorem self_piece (h : TermForm S k T) (ht : t ∈ quadrant) (hs : 0 < s) (hu : 0 < u) (hb : 0 < b)
    {l w : List (Letter 1)} (hl : l ∈ loopWords 1 1) {j : Fin 4} {J : Fin 9}
    (hw : LineDeriv j (loopPart w (plainTable w) ![b] s)
      (loopPart w (cutTable J (plainTable w)) ![b] s))
    (a : Fin 6) (c : Fin 5 → Fin 6) (hc : Function.Bijective (Sum.elim ![a] c)) (i : Fin 5)
    (hi : T.inside t.1 t.2 = u)
    (hv : ∀ α, ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part s).sum =
      markWeight u (α a) * loopPart l (massTable l) ![b] s (fun q => α (c q)) +
        waveWeight u (α a) * loopPart w (cutTable J (plainTable w)) ![b] s
          (merged i j fun q => α (c q))) :
    IntegrableOn (fun α => piece (only S k) s (t, α)) (posT 6) ∧
      pieceInt (only S k) t s =
        -(Real.exp (-u) / u * (3 * massInt 5 l ![b] s + plainInt 4 w ![b] s)) / s := by
  have h1 := term_valued h ht hs ((((mass_valued hl hb hs).mark hu a c hc fun _ => rfl).add
    ((hw.valued i).wave hu a c hc fun _ => rfl)).congr hv)
  rw [hi] at h1
  exact ⟨h1.1, by rw [h1.2]; ring⟩

/-- **A vertex with the photon `u` between the lines `a` and `a₁`.** -/
theorem vertex_piece (h : TermForm S k T) (ht : t ∈ quadrant) (hs : 0 < s) (hu : 0 < u)
    {w : List (Letter 1)} (hw : IntegrableOn (loopPart w (plainTable w) ![b] s) (posT 4))
    (a a₁ : Fin 6) (c : Fin 4 → Fin 6) (hc : Function.Bijective (Sum.elim ![a, a₁] c))
    (hi : T.inside t.1 t.2 = u)
    (hv : ∀ α, ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part s).sum =
      vertexWeight u (α a + α a₁) * loopPart w (plainTable w) ![b] s fun q => α (c q)) :
    IntegrableOn (fun α => piece (only S k) s (t, α)) (posT 6) ∧
      pieceInt (only S k) t s = Real.exp (-u) / u * plainInt 4 w ![b] s / s := by
  have h1 := term_valued h ht hs
    (((Valued.of_integrable hw).vertex hu a a₁ c hc fun _ => rfl).congr hv)
  rw [hi] at h1
  exact ⟨h1.1, by rw [h1.2]; ring⟩

theorem lines_eq {n m : ℕ} (l : List (Letter n)) (T : Pairs) (t : Fin n → ℝ) (s : ℝ)
    {β γ : Fin m → ℝ} (h : ∀ i, β i = γ i) : loopPart l T t s β = loopPart l T t s γ := by
  rw [funext h]

variable (hT : TermForms) (ht : t ∈ quadrant) (hs : 0 < s)

include hT ht hs

theorem term_001122_1 :
    IntegrableOn (fun α => piece (only (classTable 0) 1) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 0) 1) t s =
      -(Real.exp (-t.1) / t.1 * (3 * massInt 5 [e, x, a', a'] ![t.2] s +
          plainInt 4 [e, a', a'] ![t.2] s)) / s :=
  self_piece (hT 0 0 (by decide)) ht hs ht.1 ht.2 (l := [e, x, a', a']) (by decide)
    (photon_line (l := [e, a', a']) (by simp) ht.2 hs 1)
    2 ![0, 1, 3, 4, 5] (by decide) 2 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_001122_2 :
    IntegrableOn (fun α => piece (only (classTable 0) 2) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 0) 2) t s =
      -(Real.exp (-t.2) / t.2 * (3 * massInt 5 [e, a', a', x] ![t.1] s +
          plainInt 4 [e, a', a'] ![t.1] s)) / s :=
  self_piece (hT 0 1 (by decide)) ht hs ht.2 ht.1 (l := [e, a', a', x]) (by decide)
    (photon_line (l := [e, a', a']) (by simp) ht.1 hs 3)
    4 ![0, 1, 2, 3, 5] (by decide) 4 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_001212_1 :
    IntegrableOn (fun α => piece (only (classTable 1) 1) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 1) 1) t s =
      Real.exp (-t.1) / t.1 * plainInt 4 [e, a', a'] ![t.2] s / s :=
  vertex_piece (hT 1 0 (by decide)) ht hs ht.1
    (photon_line (l := [e, a', a']) (by simp) ht.2 hs 0).int
    2 3 ![0, 1, 4, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_001212_3 :
    IntegrableOn (fun α => piece (only (classTable 1) 3) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 1) 3) t s =
      Real.exp (-t.2) / t.2 * plainInt 4 [e, a', a'] ![t.1] s / s :=
  vertex_piece (hT 1 2 (by decide)) ht hs ht.2
    (photon_line (l := [e, a', a']) (by simp) ht.1 hs 0).int
    3 4 ![0, 1, 2, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_001221_2 :
    IntegrableOn (fun α => piece (only (classTable 2) 2) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 2) 2) t s =
      -(Real.exp (-t.2) / t.2 * (3 * massInt 5 [e, a', x, a'] ![t.1] s +
          plainInt 4 [e, a', a'] ![t.1] s)) / s :=
  self_piece (hT 2 1 (by decide)) ht hs ht.2 ht.1 (l := [e, a', x, a']) (by decide)
    (photon_line (l := [e, a', a']) (by simp) ht.1 hs 2)
    3 ![0, 1, 2, 4, 5] (by decide) 3 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_010122_1 :
    IntegrableOn (fun α => piece (only (classTable 3) 1) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 3) 1) t s =
      Real.exp (-t.1) / t.1 * plainInt 4 [e, a', a'] ![t.2] s / s :=
  vertex_piece (hT 3 0 (by decide)) ht hs ht.1
    (photon_line (l := [e, a', a']) (by simp) ht.2 hs 0).int
    1 2 ![0, 3, 4, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_010122_3 :
    IntegrableOn (fun α => piece (only (classTable 3) 3) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 3) 3) t s =
      -(Real.exp (-t.2) / t.2 * (3 * massInt 5 [a', e, a', x] ![t.1] s +
          plainInt 4 [a', e, a'] ![t.1] s)) / s :=
  self_piece (hT 3 2 (by decide)) ht hs ht.2 ht.1 (l := [a', e, a', x]) (by decide)
    (photon_line (l := [a', e, a']) (by simp) ht.1 hs 3)
    4 ![0, 1, 2, 3, 5] (by decide) 4 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_010212_2 :
    IntegrableOn (fun α => piece (only (classTable 4) 2) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 4) 2) t s =
      Real.exp (-t.2) / t.2 * plainInt 4 [a', e, a'] ![t.1] s / s :=
  vertex_piece (hT 4 1 (by decide)) ht hs ht.2
    (photon_line (l := [a', e, a']) (by simp) ht.1 hs 0).int
    3 4 ![0, 1, 2, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_011022_1 :
    IntegrableOn (fun α => piece (only (classTable 5) 1) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 5) 1) t s =
      -(Real.exp (-t.1) / t.1 * (3 * massInt 5 [x, e, a', a'] ![t.2] s +
          plainInt 4 [e, a', a'] ![t.2] s)) / s :=
  self_piece (hT 5 0 (by decide)) ht hs ht.1 ht.2 (l := [x, e, a', a']) (by decide)
    (photon_line (l := [e, a', a']) (by simp) ht.2 hs 0)
    1 ![0, 2, 3, 4, 5] (by decide) 1 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_011022_2 :
    IntegrableOn (fun α => piece (only (classTable 5) 2) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 5) 2) t s =
      -(Real.exp (-t.2) / t.2 * (3 * massInt 5 [a', a', e, x] ![t.1] s +
          plainInt 4 [a', a', e] ![t.1] s)) / s :=
  self_piece (hT 5 1 (by decide)) ht hs ht.2 ht.1 (l := [a', a', e, x]) (by decide)
    (photon_line (l := [a', a', e]) (by simp) ht.1 hs 3)
    4 ![0, 1, 2, 3, 5] (by decide) 4 rfl fun α => by
      change _ + (_ + 0) = _
      rw [add_zero]
      exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
        (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove]))

theorem term_012021_2 :
    IntegrableOn (fun α => piece (only (classTable 7) 2) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 7) 2) t s =
      Real.exp (-t.2) / t.2 * plainInt 4 [a', e, a'] ![t.1] s / s :=
  vertex_piece (hT 7 1 (by decide)) ht hs ht.2
    (photon_line (l := [a', e, a']) (by simp) ht.1 hs 0).int
    2 3 ![0, 1, 4, 5] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

theorem term_012021_4 :
    IntegrableOn (fun α => piece (only (classTable 7) 4) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 7) 4) t s =
      Real.exp (-t.1) / t.1 * plainInt 4 [a', e, a'] ![t.2] s / s :=
  vertex_piece (hT 7 3 (by decide)) ht hs ht.1
    (photon_line (l := [a', e, a']) (by simp) ht.2 hs 0).int
    5 0 ![1, 2, 3, 4] (by decide) rfl fun α => by
      change _ + 0 = _
      rw [add_zero]
      exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl)

/-! ### Two inner loops -/

omit hT in
/-- **Two self-energies**, with the photon `t.1` in the line `a` and the photon `t.2` in the line
`c b` of the other lines `c`. -/
theorem self_self_piece {S : Data} {k : ℕ} {T : Term} (h : TermForm S k T)
    {F₁ F₂ F₃ F₄ : (Fin 4 → ℝ) → ℝ} {v₁ v₂ v₃ v₄ : ℝ} (h₁ : Valued F₁ v₁) (h₂ : Valued F₂ v₂)
    (h₃ : Valued F₃ v₃) (h₄ : Valued F₄ v₄) (a : Fin 6) (c : Fin 5 → Fin 6)
    (hc : Function.Bijective (Sum.elim ![a] c)) (b : Fin 5) (d : Fin 4 → Fin 5)
    (hd : Function.Bijective (Sum.elim ![b] d)) (hi : T.inside t.1 t.2 = t.1 + t.2)
    (hv : ∀ α, let β := fun q => α (c (d q))
      ((T.loops t.1 t.2 α).map fun W => W.1 * W.2.part s).sum =
        markWeight t.1 (α a) * markWeight t.2 (α (c b)) * F₁ β +
          (markWeight t.1 (α a) * waveWeight t.2 (α (c b)) * F₂ β +
            (waveWeight t.1 (α a) * markWeight t.2 (α (c b)) * F₃ β +
              waveWeight t.1 (α a) * waveWeight t.2 (α (c b)) * F₄ β))) :
    IntegrableOn (fun α => piece (only S k) s (t, α)) (posT 6) ∧
      pieceInt (only S k) t s = Real.exp (-t.1) / t.1 * (Real.exp (-t.2) / t.2) *
        (9 * v₁ - 3 * v₂ - 3 * v₃ + v₄) / s := by
  have g₁ := (h₁.mark ht.2 b d hd fun _ => rfl).mark ht.1 a c hc fun _ => rfl
  have g₂ := (h₂.wave ht.2 b d hd fun _ => rfl).mark ht.1 a c hc fun _ => rfl
  have g₃ := (h₃.mark ht.2 b d hd fun _ => rfl).wave ht.1 a c hc fun _ => rfl
  have g₄ := (h₄.wave ht.2 b d hd fun _ => rfl).wave ht.1 a c hc fun _ => rfl
  have h1 := term_valued h ht hs ((g₁.add (g₂.add (g₃.add g₄))).congr fun α => by
    rw [hv α]
    simp only [mul_assoc])
  rw [hi, neg_add, Real.exp_add] at h1
  exact ⟨h1.1, by rw [h1.2]; ring⟩

theorem term_001122_3 :
    IntegrableOn (fun α => piece (only (classTable 0) 3) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 0) 3) t s =
      Real.exp (-t.1) / t.1 * (Real.exp (-t.2) / t.2) * (9 * massInt 4 [e₀, x₀, x₀] ![] s +
        6 * massInt 3 [e₀, x₀] ![] s + plainInt 2 [e₀] ![] s) / s := by
  have h := self_self_piece ht hs (hT 0 2 (by decide))
    (mass_valued_two (l := [e₀, x₀, x₀]) (by decide) hs)
    ((single_line (l := [e₀, x₀]) (by decide) hs 2).valued 3)
    ((single_line (l := [e₀, x₀]) (by decide) hs 1).valued 2)
    (none_twice hs 1 1 1 2 2 rfl) 2 ![0, 1, 3, 4, 5] (by decide) 3 ![0, 1, 2, 4]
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
    IntegrableOn (fun α => piece (only (classTable 5) 3) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 5) 3) t s =
      Real.exp (-t.1) / t.1 * (Real.exp (-t.2) / t.2) * (9 * massInt 4 [x₀, e₀, x₀] ![] s +
        3 * massInt 3 [x₀, e₀] ![] s + 3 * massInt 3 [e₀, x₀] ![] s + plainInt 2 [e₀] ![] s) /
          s := by
  have h := self_self_piece ht hs (hT 5 2 (by decide))
    (mass_valued_two (l := [x₀, e₀, x₀]) (by decide) hs)
    ((single_line (l := [x₀, e₀]) (by decide) hs 2).valued 3)
    ((single_line (l := [e₀, x₀]) (by decide) hs 0).valued 1)
    (none_twice hs 0 1 0 2 1 rfl) 1 ![0, 2, 3, 4, 5] (by decide) 3 ![0, 1, 2, 4]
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
    IntegrableOn (fun α => piece (only (classTable 3) 4) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 3) 4) t s =
      -(Real.exp (-t.1) / t.1 * (Real.exp (-t.2) / t.2) *
        (3 * massInt 3 [e₀, x₀] ![] s + plainInt 2 [e₀] ![] s)) / s := by
  have g₁ := ((Valued.of_integrable (single_line (l := [e₀, x₀]) (by decide) hs 0).int).mark
    (N := 4) ht.2 2 ![0, 1, 3] (by decide) fun _ => rfl).vertex (N := 6) ht.1 1 2 ![0, 3, 4, 5]
      (by decide) fun _ => rfl
  have g₂ := (((none_line hs 1).valued 2).wave (N := 4) ht.2 2 ![0, 1, 3] (by decide)
    fun _ => rfl).vertex (N := 6) ht.1 1 2 ![0, 3, 4, 5] (by decide) fun _ => rfl
  have h1 := term_valued (hT 3 3 (by decide)) ht hs ((g₁.add g₂).congr fun α => by
    change _ + (_ + 0) = _
    rw [add_zero]
    simp only [← mul_assoc]
    exact congrArg₂ _ (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
      (congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> simp [merged, Fin.succAbove])))
  change _ ∧ _ = Real.exp (-(t.1 + t.2)) * _ / s at h1
  rw [neg_add, Real.exp_add] at h1
  exact ⟨h1.1, by rw [h1.2]; ring⟩

theorem term_012021_6 :
    IntegrableOn (fun α => piece (only (classTable 7) 6) s (t, α)) (posT 6) ∧
    pieceInt (only (classTable 7) 6) t s =
      Real.exp (-t.1) / t.1 * (Real.exp (-t.2) / t.2) * plainInt 2 [e₀] ![] s / s := by
  have g := ((Valued.of_integrable (none_line hs 0).int).vertex (N := 4) ht.1 3 0 ![1, 2]
    (by decide) fun _ => rfl).vertex (N := 6) ht.2 2 3 ![0, 1, 4, 5] (by decide) fun _ => rfl
  have h1 := term_valued (hT 7 5 (by decide)) ht hs (g.congr fun α => by
    change _ + 0 = _
    rw [add_zero]
    simp only [← mul_assoc]
    exact congrArg _ (lines_eq _ _ _ _ fun q => by fin_cases q <;> rfl))
  change _ ∧ _ = Real.exp (-(t.1 + t.2)) * _ / s at h1
  rw [neg_add, Real.exp_add] at h1
  exact ⟨h1.1, by rw [h1.2]; ring⟩

/-! ### The sum -/

omit ht hs in
/-- **The pieces of the 16 terms are integrable** over the electron parameters. -/
theorem single_integrable : GroupIntegrable singleTerms := by
  intro i k hk t ht s hs
  fin_cases i <;> simp [singleTerms] at hk
  · rcases hk with rfl | rfl | rfl
    exacts [(term_001122_1 hT ht hs).1, (term_001122_2 hT ht hs).1,
      (term_001122_3 hT ht hs).1]
  · rcases hk with rfl | rfl
    exacts [(term_001212_1 hT ht hs).1, (term_001212_3 hT ht hs).1]
  · subst hk
    exact (term_001221_2 hT ht hs).1
  · rcases hk with rfl | rfl | rfl
    exacts [(term_010122_1 hT ht hs).1, (term_010122_3 hT ht hs).1,
      (term_010122_4 hT ht hs).1]
  · subst hk
    exact (term_010212_2 hT ht hs).1
  · rcases hk with rfl | rfl | rfl
    exacts [(term_011022_1 hT ht hs).1, (term_011022_2 hT ht hs).1,
      (term_011022_3 hT ht hs).1]
  · rcases hk with rfl | rfl | rfl
    exacts [(term_012021_2 hT ht hs).1, (term_012021_4 hT ht hs).1,
      (term_012021_6 hT ht hs).1]

omit ht hs in
/-- **The sum of the 16 subtraction terms in which every inner loop contains one photon.** The last
summand comes from the terms with two inner loops: in one the mass insertion, in the other the
derivative of the remaining loop. -/
theorem single_sum : ∀ t ∈ quadrant, ∀ s, 0 < s → groupSum singleTerms t s =
    -(Copies.singular t.1 * Copies.onePart t.2 s + Copies.singular t.2 * Copies.onePart t.1 s) / 2 +
      Copies.singular t.1 * Copies.singular t.2 * Copies.nonePart 2 s +
      Copies.singularTwo (fun _ => -(3 / 16)) t * Copies.nonePart 1 s := by
  intro t ht s hs
  have ht' : t.swap ∈ quadrant := ⟨ht.2, ht.1⟩
  have p₁ := plain_turn ht.1 s
  have p₂ := plain_turn ht.2 s
  have m₁ : massInt 3 [x₀, e₀] ![] s = massInt 3 [e₀, x₀] ![] s := by
    obtain ⟨-, -, ⟨_, h⟩⟩ := lowerSymmetry
    simpa only [loopRest_mass] using h.rest (t := ![]) (fun i => i.elim0) s
  simp only [loopRest_plain] at p₁ p₂
  rw [onePart_classes ht.1 hs, onePart_classes ht.2 hs, nonePart_one hs, nonePart_two hs]
  simp only [loopRest_mass]
  simp only [groupSum, Fin.sum_univ_succ, Fin.sum_univ_zero, classCount, singleTerms,
    Copies.singular, Copies.singularTwo]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.succ_zero_eq_one, Matrix.cons_val_one]
  simp
  rw [(term_001122_1 hT ht hs).2, (term_001122_1 hT ht' hs).2, (term_001122_2 hT ht hs).2,
    (term_001122_2 hT ht' hs).2, (term_001122_3 hT ht hs).2, (term_001122_3 hT ht' hs).2,
    (term_001212_1 hT ht hs).2, (term_001212_1 hT ht' hs).2, (term_001212_3 hT ht hs).2,
    (term_001212_3 hT ht' hs).2, (term_001221_2 hT ht hs).2, (term_001221_2 hT ht' hs).2,
    (term_010122_1 hT ht hs).2, (term_010122_1 hT ht' hs).2, (term_010122_3 hT ht hs).2,
    (term_010122_3 hT ht' hs).2, (term_010122_4 hT ht hs).2, (term_010122_4 hT ht' hs).2,
    (term_010212_2 hT ht hs).2, (term_010212_2 hT ht' hs).2, (term_011022_1 hT ht hs).2,
    (term_011022_1 hT ht' hs).2, (term_011022_2 hT ht hs).2, (term_011022_2 hT ht' hs).2,
    (term_011022_3 hT ht hs).2, (term_011022_3 hT ht' hs).2, (term_012021_2 hT ht hs).2,
    (term_012021_2 hT ht' hs).2, (term_012021_4 hT ht hs).2, (term_012021_4 hT ht' hs).2,
    (term_012021_6 hT ht hs).2, (term_012021_6 hT ht' hs).2]
  simp only [Prod.fst_swap, Prod.snd_swap, m₁, p₁, p₂, Real.exp_add]
  ring

end

end QED.FourLoop.QuenchedLoop.Electron
end
