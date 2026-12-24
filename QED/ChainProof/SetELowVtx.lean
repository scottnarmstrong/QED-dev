/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterVtx
public import QED.ChainProof.SetELetterMass
import QED.ThreeLoopE.SetEMassFac
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Letters of two photons that are one two-loop block

* `low_vtx`: a term of the data whose only block is a sharp two-loop vertex block, with the damping
  of both photons. Its value is a multiple of `vtxDamp`, by a letter certificate.
* `low_mass`: a term whose only block is a massive two-loop block. Its value is a multiple of
  `massVal`, by a letter certificate for `massTwoTab`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine

namespace QED.ChainProof.SetECrossMaj

/-- The split of a term into one block. -/
def soloSplit (n : ℕ) (F : Fac) (ex : List (List ℕ)) (reps : List (ℕ × CPoly)) (Q : CPoly) :
    Split := ⟨2, n, [F], ex, reps, [[Q]]⟩

/-- Whether `k` times the data of `C` is `d / 2` times `Q`, in the variables of `vtxXR`. -/
def soloEq (q : List (ℤ × ℤ)) (C : LetterCert) (k : ℤ) (Q : CPoly) : Bool :=
  CPoly.allZero (CPoly.sub (CPoly.mul [([], k)] (CPoly.subst (vtxXR q) C.data))
    (CPoly.mul [([1], 1)] Q))

/-- The electron integral of a term with one block. -/
theorem solo_val {D : ThmR.Data} {X : ThmR.Term} {n : ℕ} {F : Fac} {ex : List (List ℕ)}
    {reps : List (ℕ × CPoly)} {Q : CPoly} {ks : List ℕ}
    (h : (soloSplit n F ex reps Q).check D X = true)
    (hc : OneLetter.cstOK (soloSplit n F ex reps Q) D X ks = true) {d : ℝ} {a : Fin 2 → ℝ}
    (ha : ∀ i, 0 < a i) {v : ℝ}
    (hF : IntegrableOn (fun x => Q.eval (F.pt (2 + n) (d / 2) a x) * F.w (d / 2) a x) (orth _) ∧
      F.val (2 + n) (d / 2) a Q = v) :
    IntegrableOn (fun y : Fin n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin n), D.letter X d (Fin.append a y) =
        (Real.exp (-(ks.map (OneLetter.ph a)).sum) * v : ℝ) := by
  have h := Split.sound _ D X h d a ha fun Ns hN b hb => by
    obtain rfl := List.mem_singleton.1 hN
    match b, hb with
    | 0, _ => exact hF.1
  refine ⟨h.1, h.2.trans (congrArg Complex.ofReal ?_)⟩
  rw [OneLetter.cst_eq hc a]
  refine congrArg _ ?_
  change [∏ b : Fin 1, _].sum = _
  rw [List.sum_singleton, Fin.prod_univ_one]
  exact hF.2

/-- **A sharp vertex block of two photons.** -/
theorem low_vtx {D : ThmR.Data} {X : ThmR.Term} {n : ℕ} {q : List (ℤ × ℤ)} {ls : List ℕ}
    {ex : List (List ℕ)} {reps : List (ℕ × CPoly)} {Q : CPoly} {C : LetterCert} {k : ℤ}
    (h : (soloSplit n (vtxFac (2 + n) 0 1 q ls) ex reps Q).check D X = true)
    (hc : OneLetter.cstOK (soloSplit n (vtxFac (2 + n) 0 1 q ls) ex reps Q) D X [0, 1] = true)
    (hn : ls.length = q.length) (hd : ls.Nodup) (hp : ∀ l ∈ ls, 2 ≤ l ∧ l < 2 + n)
    (hC : VtxValue q C 1) (hQ : soloEq q C k Q = true) {d : ℝ} (h4 : 4 < d) {a : Fin 2 → ℝ}
    (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin n), D.letter X d (Fin.append a y) =
        2 * k / d * vtxDamp q C.value d (a 0) (a 1) := by
  have hd0 : d ≠ 0 := by linarith
  have h2 := vtxFac_val (N := 2 + n) (q := q) (ls := ls) two_pos one_lt_two hn hd hp ha
    (by linarith : 2 < d / 2) hC (P := Q) (c := 2 * k / d) fun x => by
      have e := CPoly.eval_eq_zero_of_allZero hQ (vtxVar q (a 0) (a 1) (d / 2) x)
      have e0 : vtxVar q (a 0) (a 1) (d / 2) x 0 = d / 2 := rfl
      rw [CPoly.eval_sub, CPoly.eval_mul, CPoly.eval_mul, CPoly.eval_subst] at e
      simp only [eval_vtxXR, CPoly.eval_cons, CPoly.eval_nil, Mono.eval_cons, Mono.eval_nil,
        e0] at e
      change Q.eval (vtxVar q (a 0) (a 1) (d / 2) x) =
        2 * k / d * C.data.eval fun m => vtxAtom q (a 0) (a 1) (d / 2) m x
      push_cast at e
      field_simp
      linarith
  obtain ⟨i, e⟩ := solo_val h hc ha h2
  refine ⟨i, e.trans ?_⟩
  have e1 : (([0, 1] : List ℕ).map (OneLetter.ph a)).sum = a 0 + a 1 := by
    simp [OneLetter.ph]
  rw [e1, vtxDamp, vtxVal, Complex.ofReal_re]
  push_cast
  ring_nf
  rfl

/-- **A massive two-loop block of two photons.** -/
theorem low_mass {D : ThmR.Data} {X : ThmR.Term} {n : ℕ} {q : List (ℤ × ℤ)} {ls : List ℕ}
    {ex : List (List ℕ)} {reps : List (ℕ × CPoly)} {Q V : CPoly} {C : LetterCert} {k : ℤ}
    (h : (soloSplit n (massTwoFac (2 + n) 0 1 q ls) ex reps Q).check D X = true)
    (hc : OneLetter.cstOK (soloSplit n (massTwoFac (2 + n) 0 1 q ls) ex reps Q) D X [] = true)
    (hn : ls.length = q.length) (hd : ls.Nodup) (hp : ∀ l ∈ ls, 2 ≤ l ∧ l < 2 + n)
    (hq : massOK q = true) (hC : C.check (massTwoTab q) = true) (h1 : C.kNum = [([], 1)])
    (h2 : C.kDen = [([], 1)]) (hQ : CPoly.eqv Q (CPoly.smul k C.data) = true)
    (hV : CPoly.eqv C.value V = true) {d : ℝ} (h4 : 4 < d) {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin n), D.letter X d (Fin.append a y) = k * massC q V d (a 0) (a 1) := by
  have hs : 0 ≤ d / 2 := by linarith
  set S := massTwoBlock q (a 0) (a 1) (d / 2) (ha 0) (ha 1) hs (massOK_iff hq) with hS
  have h3 := massTwoFac_val (N := 2 + n) (q := q) (ls := ls) two_pos one_lt_two hn hd hp
    (Nat.le_add_right 2 n) ha hs (massOK_iff hq) Q
  have c1 := (LetterCert.sound (massTwoTab q) C S hC (fun _ => 1)
    (mem_orth.2 fun _ => one_pos) (by rw [h2]; simp [Mono.eval_nil])).2
  rw [h1, h2] at c1
  simp only [CPoly.eval_cons, CPoly.eval_nil, Mono.eval_nil, Int.cast_one, mul_one, add_zero,
    div_one, one_mul] at c1
  have c2 : S.val Q = k * massVal q V d (a 0) (a 1) := by
    have e1 : S.val Q = k * S.val C.data := by
      rw [Block.val, Block.val, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [CPoly.eval_of_eqv hQ, CPoly.eval_smul]
      ring
    have e2 : S.val C.value = S.val V := by
      rw [Block.val, Block.val]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [CPoly.eval_of_eqv hV]
    rw [e1, c1, e2]
    rfl
  obtain ⟨i, e⟩ := solo_val h hc ha ⟨h3.1, h3.2.trans c2⟩
  refine ⟨i, e.trans ?_⟩
  simp [massC]

end QED.ChainProof.SetECrossMaj
