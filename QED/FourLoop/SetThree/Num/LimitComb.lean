/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneD.Num.RedCheck
import Mathlib.Tactic.Ring

/-!
# A kernel check for combinations of rows of polynomials

`combK` checks that a sum of rows of polynomials in `t = d - 4` and `T`, each multiplied by a
polynomial and by powers of fixed factors, vanishes to a given order in `t` in each column. It uses
the operations of the checks for group I(d) (`RedCheck`).

* `combK_ok`: what the check proves.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.FourLoop.QuenchedLoop.Num.Red

namespace QED.FourLoop.SetThree.Num

/-- A row of polynomials with its multiplier `p * (k * ∏ f ^ e)`. -/
structure Piece where
  /-- The polynomial in the multiplier. -/
  p : List (List ℤ)
  /-- The integer in the multiplier. -/
  k : ℕ
  /-- The exponents of the factors in the multiplier. -/
  e : List ℕ
  /-- The row. -/
  r : List (List (List ℤ))

/-- The entry `b` of the row times the multiplier. -/
noncomputable def Piece.val (F : List (List (List ℤ))) (c : Piece) (b : ℕ) (t s : ℝ) : ℝ :=
  pv c.p t s * (c.k * mon F c.e t s) * pv (c.r.getD b []) t s

/-- Adds the pieces to the row `u`. A piece with the multiplier zero is not read. -/
noncomputable def piecesK (X Y M N : ℕ) (F : List Po) (l : List Piece) :
    List Po → (List Po → Bool) → Bool :=
  List.rec (motive := fun _ => List Po → (List Po → Bool) → Bool) (fun u c => c u)
    (fun a _ ih u c => monK M F a.e (.nat a.k) fun q => loadK X Y M N a.p fun p =>
      mulK M p q fun q => cif Nat.beq q.n (nat_lit 0) then ih u c else
        mapK (loadK X Y M N) a.r fun r => axpyK M q r u fun u => ih u c) l

/-- **The check of a combination of rows** to the orders `j` in `t`. -/
noncomputable def combK (W D J : ℕ) (F : List (List (List ℤ))) (l : List Piece) (j : List ℕ) :
    Bool :=
  force (Nat.succ (Nat.shiftLeft (nat_lit 1) W)) fun X => force (Nat.mul W D) fun S =>
  force (Nat.shiftLeft (nat_lit 1) S) fun Y =>
  force (Nat.shiftLeft (nat_lit 1) (Nat.mul S J)) fun M => force (Nat.sub M (nat_lit 1)) fun N =>
  mapK (loadK X Y M N) F fun F =>
  piecesK X Y M N F l [] fun u => testK S D (Nat.pred X) j u

theorem piecesK_ok {W D J : ℕ} {Fq : List Po} {F : List (List (List ℤ))}
    (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) : ∀ (l : List Piece) {u : List Po}
    {h : ℕ → ℝ → ℝ → ℝ}, RowRp W D J u h → ∀ c,
      piecesK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq l u c = true →
        ∃ v, c v = true ∧
          RowRp W D J v fun b t s => h b t s + (l.map fun a => a.val F b t s).sum
  | [], u, h, hu, c, H => ⟨u, H, fun b => (hu b).of_eq fun t s => by simp⟩
  | a :: l, u, h, hu, c, H => by
    have H' : monK (2 ^ (W * D * J)) Fq a.e (.nat a.k) (fun q =>
      loadK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) a.p fun p =>
        mulK (2 ^ (W * D * J)) p q fun q => cif Nat.beq q.n (nat_lit 0) then
          piecesK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq l u c else
          mapK (loadK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1)) a.r
            fun r => axpyK (2 ^ (W * D * J)) q r u fun u =>
              piecesK (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq l u
                c) = true := H
    obtain ⟨q, H', hq⟩ := monK_ok hF _ (nat_ok _) _ H'
    obtain ⟨p, H', hp⟩ := loadK_ok _ _ H'
    obtain ⟨g, H', hg⟩ := mulK_ok hp hq _ H'
    rcases QED.DimReg.GaussCert.cond_true H' with ⟨h0, H'⟩ | ⟨-, H'⟩
    · obtain ⟨w, h1, hw⟩ := piecesK_ok hF l hu _ H'
      refine ⟨w, h1, fun b => (hw b).of_eq fun t s => ?_⟩
      have h2 := congrFun (congrFun (hg.eq_zero (Nat.eq_of_beq_eq_true h0)) t) s
      simp only [Pi.mul_apply, Pi.zero_apply] at h2
      simp only [List.map_cons, List.sum_cons, Piece.val, h2, zero_mul, zero_add]
    obtain ⟨r, H', hr⟩ := load_row _ _ H'
    obtain ⟨v, H', hv⟩ := axpyK_ok hg _ _ hr hu _ H'
    obtain ⟨w, h1, hw⟩ := piecesK_ok hF l hv _ H'
    refine ⟨w, h1, fun b => (hw b).of_eq fun t s => ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, List.map_cons, List.sum_cons, Piece.val]
    ring

/-- **What the check proves**: the sum of the pieces is a power of `t` times a polynomial. -/
theorem combK_ok {W D J : ℕ} {F : List (List (List ℤ))} {l : List Piece} {j : List ℕ}
    (h : combK W D J F l j = true) (hj : ∀ i ∈ j, i ≤ J) :
    ∀ b < j.length, ∃ g : List (ℕ × ℕ × ℤ), ∀ t s,
      (l.map fun a => a.val F b t s).sum = t ^ j.getD b 0 * evL g (s - 1) t := by
  simp only [combK, force_eq] at h
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, Nat.sub_eq,
    Nat.succ_eq_add_one] at h
  obtain ⟨F', h, hF⟩ := mapK_ok (S := fun q p => Rp W D J q (pv p))
    (fun a _ c h => loadK_ok a c h) _ h
  obtain ⟨v, h, hv⟩ := piecesK_ok hF l (h := fun _ => 0) (u := [])
    (fun b => by simpa using Rp.zero) _ h
  intro b hb
  obtain ⟨g, hg⟩ := testK_ok h hv hj b hb
  exact ⟨g, fun t s => by rw [← hg]; simp⟩

end QED.FourLoop.SetThree.Num
end
