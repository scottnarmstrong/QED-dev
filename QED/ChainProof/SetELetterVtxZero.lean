/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterVtx
import QED.ThreeLoopE.SetESplitEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Letters whose sharp two-loop block integrates to zero

* `zeroCert T prim`: the certificate whose data are the sum of the integrations by parts of `prim`;
  its value is `0`.
* `letterEq_vtx₀`: a letter that is a massive line times such a vertex block has the value `0`, that
  is `LetterEq` with the empty list.
-/

@[expose] public section

open MeasureTheory Set
open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ChainProof.SetECrossDom

namespace QED.ChainProof.SetECrossMaj

/-- The certificate of a sum of integrations by parts. -/
def zeroCert (T : Table) (prim : List (ℕ × CPoly)) : LetterCert where
  data := CPoly.sum (prim.map fun p => T.ibp p.1 p.2)
  kNum := [([], 1)]
  kDen := [([], 1)]
  value := []
  prim := prim
  mult := []

/-- **A letter with a sharp two-loop block of value zero.** The line `l` has the photon `i`, the
block has the photons `j`, `k`, the lines `ls` and the numerator `Q`; `c` times `Q` is the sum of
the integrations by parts of `prim`. -/
theorem letterEq_vtx₀ {w : ℂ → ℂ} {D : ThmR.Data} {r i l j k n : ℕ} {q : List (ℤ × ℤ)}
    {ls : List ℕ} {ex : List (List ℕ)} {reps : List (ℕ × CPoly)} {P Q : CPoly}
    {prim : List (ℕ × CPoly)} {c : ℤ}
    (h : (vtxSplit i l j k n q ls ex reps P Q).check D (D.terms.getD r ⟨0, [], []⟩) = true)
    (hi : i < 3) (hl : 3 ≤ l) (hl' : l < 3 + n) (hj : j < 3) (hk : k < 3)
    (hn : ls.length = q.length) (hd : ls.Nodup) (hp : ∀ l ∈ ls, 3 ≤ l ∧ l < 3 + n)
    (hq : VtxConv q) (hC : (zeroCert (vtxTable q) prim).check (vtxTable q) = true) (hc : c ≠ 0)
    (hV : CPoly.allZero (CPoly.sub (CPoly.subst (vtxXR q) (zeroCert (vtxTable q) prim).data)
      (CPoly.smul c Q)) = true) :
    LetterEq (q := n) (dataLetter w D r) [] :=
  letterEq_of fun d h4 _ a ha => by
    have h1 := oneFac_val (N := 3 + n) (l := l) ha hi hl hl' (by linarith : 0 < d) P
    have h2 := vtxFac_val (N := 3 + n) (q := q) (ls := ls) hj hk hn hd hp ha
      (by linarith : 2 < d / 2) (vtxValue_of hq hC (k := 1) rfl rfl) (P := Q) (c := (c : ℝ)⁻¹)
      fun x => by
        have e := CPoly.eval_eq_zero_of_allZero hV (vtxVar q (a ⟨j, hj⟩) (a ⟨k, hk⟩) (d / 2) x)
        rw [CPoly.eval_sub, CPoly.eval_smul, CPoly.eval_subst] at e
        simp only [eval_vtxXR] at e
        have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
        rw [eq_inv_mul_iff_mul_eq₀ hc']
        linarith
    obtain ⟨u, e⟩ := Split.sound _ D _ h d a ha fun Ns hN b hb => by
      obtain rfl := List.mem_singleton.1 hN
      match b, hb with
      | 0, _ => exact h1.1
      | 1, _ => exact h2.1
    refine ⟨u.const_mul (w d), ?_⟩
    have h0 : ([[P, Q]].map fun Ns => ∏ b : Fin 2,
        ((vtxSplit i l j k n q ls ex reps P Q).fac b).val (3 + n) (d / 2) a (Ns.getD b [])).sum =
          0 := by
      rw [List.map_cons, List.map_nil, List.sum_singleton, Fin.prod_univ_two]
      refine mul_eq_zero_of_right _ (h2.2.trans ?_)
      simp [zeroCert]
    have e' : ∫ y in orth (Fin n), D.letter (D.terms.getD r ⟨0, [], []⟩) d (Fin.append a y) =
        ((0 : ℝ) : ℂ) :=
      e.trans (congrArg Complex.ofReal (mul_eq_zero_of_right _ h0))
    rw [eInt]
    simp only [dataLetter]
    rw [integral_const_mul, e']
    simp [lsum]

end QED.ChainProof.SetECrossMaj
