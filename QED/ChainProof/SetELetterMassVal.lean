/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterMass
public import QED.ThreeLoopE.SetEEnginePack
import QED.ChainProof.SetECrossDeduce
import Mathlib.Tactic.Linarith

/-!
# Values of massive two-loop blocks

* `massVal_cert`: the value of a certificate that passes `packedCheck`.
* `letter_mass`: the electron integral of a term with two photons that is one massive block.
* `LetterEq.congr_val`: `LetterEq` with another form of the value.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- **The value of a certificate** on a massive two-loop block. -/
theorem massVal_cert {q : List (ℤ × ℤ)} {C : LetterCert} {p : Pack.Par}
    (h : C.packedCheck p (massTwoTab q) = true) (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2)
    {d a b : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (hb : 0 < b) (x₀ : Fin q.length → ℝ)
    (hx : x₀ ∈ orth (Fin q.length)) (hD : C.kDen.eval (fun i => mtAtom q a b (d / 2) i x₀) ≠ 0) :
    massVal q C.data d a b = C.kNum.eval (fun i => mtAtom q a b (d / 2) i x₀) /
      C.kDen.eval (fun i => mtAtom q a b (d / 2) i x₀) * massVal q C.value d a b :=
  (LetterCert.packedCheck_sound p _ C
    (massTwoBlock q a b (d / 2) ha hb (by linarith) hq) h x₀ hx hD).2

/-- `LetterEq` with another form of the value. -/
theorem LetterEq.congr_val {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ} {L L' : List LVal}
    (h : LetterEq T L) (e : ∀ (d : ℝ) (a : Fin 3 → ℝ), 4 < d → (∀ i, 0 < a i) →
      lsum L d a = lsum L' d a) : LetterEq T L' := by
  refine ⟨h.1, h.2.mono₂ (phAll_of (P := fun d a => photonSym (lsum L d) a =
    photonSym (lsum L' d) a) fun d h4 _ a ha => ?_) fun d a _ k k' => k.trans k'⟩
  exact photonSym_congr fun s => e d _ h4 fun i => ha _

/-- **A term with two photons which is one massive two-loop block**: its electron integral is the
value of its numerator. -/
theorem letter_mass {D : ThmR.Data} {X : ThmR.Term} {n : ℕ} {q : List (ℤ × ℤ)} {ls : List ℕ}
    {reps : List (ℕ × CPoly)} {Q : CPoly}
    (h : Split.check ⟨2, n, [massTwoFac (2 + n) 0 1 q ls], [[0]], reps, [[Q]]⟩ D X = true)
    (hn : ls.length = q.length) (hd : ls.Nodup) (hp : ∀ l ∈ ls, 2 ≤ l ∧ l < 2 + n)
    (hq : ∀ k ∈ q, 0 ≤ k.1 ∧ 0 ≤ k.2 ∧ 0 < k.1 + k.2) {d : ℝ} (h0 : 0 < d) {a : Fin 2 → ℝ}
    (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin n), D.letter X d (Fin.append a y) = (massVal q Q d (a 0) (a 1) : ℝ) := by
  have hv := massTwoFac_val (N := 2 + n) (i := 0) (j := 1) two_pos one_lt_two hn hd hp
    (Nat.le_add_right 2 n) ha (by linarith : 0 ≤ d / 2) hq Q
  obtain ⟨i, e⟩ := Split.sound _ D X h d a ha fun Ns hN b hb => by
    obtain rfl := List.mem_singleton.1 hN
    match b, hb with
    | 0, _ => exact hv.1
  refine ⟨i, e.trans (congrArg Complex.ofReal ?_)⟩
  have hx : X.ex.length = 1 := by
    simp only [Split.check, Bool.and_eq_true] at h
    obtain ⟨-, -, -, -, hx, -⟩ := h
    simp only [Split.exOK, Bool.and_eq_true, beq_iff_eq] at hx
    simpa using hx.1
  obtain ⟨p, hp'⟩ := List.length_eq_one_iff.1 hx
  have hz : Split.cst ⟨2, n, [massTwoFac (2 + n) 0 1 q ls], [[0]], reps, [[Q]]⟩ D X a = 0 := by
    simp [Split.cst, hp']
  rw [hz, neg_zero, Real.exp_zero, one_mul]
  change [∏ b : Fin 1, _].sum = _
  rw [List.sum_singleton, Fin.prod_univ_one]
  exact hv.2

end QED.ChainProof.SetECrossMaj
