/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterForm
public import QED.ThreeLoopE.SetESplitBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Letters with a sharp two-loop vertex block

A term of the data with three photons whose blocks are one massive line with the photon `i` and a
sharp two-loop vertex block with the photons `j`, `k`.

* `vtxVal q V d a b`: the integral of the polynomial `V` in the atoms of `vtxTable q`.
* `vtxDamp`: the same times the damping `exp (-(a + b))` of the photons of the block.
* `letterEq_vtx`: the kernel check of the split, the value of the block (`VtxValue`) and the
  identity of the numerators (`liftEq`) give `LetterEq`.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- The value of the numerator `V` on the sharp two-loop block `q`. -/
noncomputable def vtxVal (q : List (ℤ × ℤ)) (V : CPoly) (d a b : ℝ) : ℝ :=
  ∫ x in orth (Fin q.length), V.eval (fun i => vtxAtom q a b (d / 2) i x) *
    loopU (vtxU q) (vtxV q) a b x ^ (-(d / 2))

/-- The value of the block with the damping of its two photons, as a factor of `LVal`. -/
noncomputable def vtxDamp (q : List (ℤ × ℤ)) (V : CPoly) (d : ℂ) (a b : ℝ) : ℂ :=
  (Real.exp (-(a + b)) * vtxVal q V d.re a b : ℝ)

/-- The split into the massive line `l` with the photon `i` and the vertex block. -/
def vtxSplit (i l j k n : ℕ) (q : List (ℤ × ℤ)) (ls : List ℕ) (ex : List (List ℕ))
    (reps : List (ℕ × CPoly)) (P Q : CPoly) : Split :=
  ⟨3, n, [oneFac (3 + n) i l, vtxFac (3 + n) j k q ls], ex, reps, [[P, Q]]⟩

/-- **The electron integral of a letter with a vertex block.** -/
theorem letter_vtx {D : ThmR.Data} {X : ThmR.Term} {i l j k n : ℕ} {q : List (ℤ × ℤ)}
    {ls : List ℕ} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)} {P Q V : CPoly}
    {st : List (ℕ × ℕ)} {m : ℤ} (h : (vtxSplit i l j k n q ls ex reps P Q).check D X = true)
    (hc : OneLetter.cstOK (vtxSplit i l j k n q ls ex reps P Q) D X [j, k] = true)
    (hi : i < 3) (hl : 3 ≤ l) (hl' : l < 3 + n) (hj : j < 3) (hk : k < 3)
    (hn : ls.length = q.length) (hd : ls.Nodup) (hp : ∀ l ∈ ls, 3 ≤ l ∧ l < 3 + n)
    (hC : VtxValue q (liftCert (vtxTable q) V st) m)
    (hV : liftEq q V st [([], 1)] [([1], 1)] Q = true)
    {d : ℝ} (h4 : 4 < d) {a : Fin 3 → ℝ}
    (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun y : Fin n → ℝ => D.letter X d (Fin.append a y)) (orth _) ∧
      ∫ y in orth (Fin n), D.letter X d (Fin.append a y) =
        (Real.exp (-(a ⟨j, hj⟩ + a ⟨k, hk⟩)) *
          ((∫ x in Ioi 0, P.eval (oneVar (d / 2) (a ⟨i, hi⟩) x) * OneFix.oneW d (a ⟨i, hi⟩) x) *
            (2 / d * (m * vtxVal q V d (a ⟨j, hj⟩) (a ⟨k, hk⟩)))) : ℝ) := by
  have h1 := oneFac_val (N := 3 + n) (l := l) ha hi hl hl' (by linarith : 0 < d) P
  have h2 := vtxFac_val (N := 3 + n) (q := q) (ls := ls) hj hk hn hd hp ha
    (by linarith : 2 < d / 2) hC (P := Q) (c := 2 / d) fun x => by
      have e := eval_of_liftEq hV (a ⟨j, hj⟩) (a ⟨k, hk⟩) (d / 2) x
      have e0 : vtxVar q (a ⟨j, hj⟩) (a ⟨k, hk⟩) (d / 2) x 0 = d / 2 := rfl
      have e1 : (liftCert (vtxTable q) V st).data = liftAll (vtxTable q) V st := rfl
      simp only [CPoly.eval_cons, CPoly.eval_nil, Mono.eval_cons, Mono.eval_nil, e0] at e
      rw [e1]
      have hd0 : d ≠ 0 := by linarith
      push_cast at e
      field_simp
      linarith
  have h := Split.sound _ D X h d a ha fun Ns hN b hb => by
    obtain rfl := List.mem_singleton.1 hN
    match b, hb with
    | 0, _ => exact h1.1
    | 1, _ => exact h2.1
  refine ⟨h.1, h.2.trans (congrArg Complex.ofReal ?_)⟩
  rw [OneLetter.cst_eq hc a]
  refine congrArg₂ (· * ·) ?_ ?_
  swap
  · change [∏ b : Fin 2, _].sum = _
    rw [List.sum_singleton, Fin.prod_univ_two]
    exact congrArg₂ (· * ·) h1.2 h2.2
  change Real.exp (-(OneLetter.ph a j + (OneLetter.ph a k + 0))) = _
  simp only [OneLetter.ph, hj, hk, dite_true, add_zero]

/-- `LetterEq` from the value at positive photon parameters, with the photons renamed. -/
theorem letterEq_perm {q : ℕ} {T : ℂ → (Fin (3 + q) → ℝ) → ℂ} {L : List LVal}
    (t : Equiv.Perm (Fin 3)) (h : ∀ d : ℝ, 4 < d → d < 5 → ∀ a : Fin 3 → ℝ, (∀ i, 0 < a i) →
      IntegrableOn (fun y => T d (Fin.append a y)) (orth (Fin q)) ∧
        eInt (T d) a = lsum L d (a ∘ t)) :
    LetterEq T L := by
  refine ⟨phAll_of fun d h4 h5 a ha => (h d h4 h5 a ha).1, phAll_of fun d h4 h5 a ha => ?_⟩
  simp only [photonSym]
  refine congrArg _ ((Finset.sum_congr rfl fun σ _ => (h d h4 h5 _ fun i => ha _).2).trans ?_)
  exact Equiv.sum_comp (Equiv.mulRight t) fun s : Equiv.Perm (Fin 3) => lsum L d (a ∘ s)

/-- **`LetterEq` for a letter with a vertex block.** The outer factor `P` is `w'` times the
integral `f`, and `t` sends `0, 1, 2` to the photons `i, j, k`. -/
theorem letterEq_vtx {w : ℝ} {D : ThmR.Data} {r : ℕ} (t : Equiv.Perm (Fin 3)) {l n : ℕ}
    {q : List (ℤ × ℤ)} {ls : List ℕ} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)} {P Q V : CPoly}
    {st : List (ℕ × ℕ)} {m : ℤ}
    (h : (vtxSplit (t 0) l (t 1) (t 2) n q ls ex reps P Q).check D
      (D.terms.getD r ⟨0, [], []⟩) = true)
    (hc : OneLetter.cstOK (vtxSplit (t 0) l (t 1) (t 2) n q ls ex reps P Q) D
      (D.terms.getD r ⟨0, [], []⟩) [t 1, t 2] = true)
    (hl : 3 ≤ l) (hl' : l < 3 + n) (hn : ls.length = q.length) (hd : ls.Nodup)
    (hp : ∀ l ∈ ls, 3 ≤ l ∧ l < 3 + n)
    (hC : VtxValue q (liftCert (vtxTable q) V st) m)
    (hV : liftEq q V st [([], 1)] [([1], 1)] Q = true)
    {c : ℂ → ℂ} {f : ℝ → ℝ → ℝ}
    (hP : ∀ d b : ℝ, 4 < d → 0 < b → ((w * ((∫ x in Ioi 0, P.eval (oneVar (d / 2) b x) *
      OneFix.oneW d b x) * (2 / d * m)) : ℝ) : ℂ) = c d * f d b) :
    LetterEq (q := n) (dataLetter (fun _ => (w : ℂ)) D r) [.two c (cx f) (vtxDamp q V)] :=
  letterEq_perm t fun d h4 _ a ha => by
    obtain ⟨i, e⟩ := letter_vtx h hc (t 0).2 hl hl' (t 1).2 (t 2).2 hn hd hp hC hV h4 ha
    refine ⟨i.const_mul (w : ℂ), ?_⟩
    rw [eInt]
    simp only [dataLetter]
    rw [integral_const_mul, e, lsum, List.map_cons, List.map_nil, List.sum_singleton]
    simp only [LVal.val, cx, vtxDamp, Complex.ofReal_re, Function.comp_apply, Fin.eta]
    rw [← mul_assoc (c _), ← hP d (a (t 0)) h4 (ha _)]
    push_cast
    ring

/-- The numerator of the massive line in the vertex letters of f3b and f3g, in the atoms of
`oneFac`: `-4 (d - 1) (d - 2)` times that of the Pauli part of the one-loop vertex. -/
def vtxOut : CPoly :=
  [([0, 0, 1, 1], -32), ([0, 0, 2, 1], -32), ([1, 0, 1, 1], 96), ([1, 0, 2, 1], 128),
    ([2, 0, 1, 1], -64), ([2, 0, 2, 1], -160), ([3, 0, 2, 1], 64)]

theorem int_vtxOut (d b : ℝ) : ∫ x in Ioi 0, vtxOut.eval (oneVar (d / 2) b x) *
    OneFix.oneW d b x = -4 * (d - 1) * (d - 2) * OneBlock.fFix d b := by
  rw [OneBlock.fFix, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [vtxOut, CPoly.eval_cons, CPoly.eval_nil, Mono.eval_cons, Mono.eval_nil, oneVar]
  push_cast
  ring

end QED.ChainProof.SetECrossMaj
