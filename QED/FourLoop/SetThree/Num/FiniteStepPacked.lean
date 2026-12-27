/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.FiniteStep
public import QED.FourLoop.SetThree.Num.PackedLoad
import Mathlib.Tactic.Ring

/-!
# The finite check of a derivative with packed numbers

`stepN` is the check `stepK` for entries and rows whose polynomials are packed numbers (`PEnt`,
`PRow`). The kernel reads the numbers directly, not through lists of integers. `stepN_bigO` is the
conclusion of `stepK_bigO` for the unpacked data.
-/

@[expose] public section

open QED.Algebra.CompactCert
open QED.DimReg.GaussCert (evL forceZ_eq)
open QED.FourLoop.QuenchedLoop.Num.Red

namespace QED.FourLoop.SetThree.Num

/-- A row of packed polynomials with a common denominator. -/
structure PRow where
  /-- The integer in the denominator. -/
  con : ℕ
  /-- The powers of the factors in the denominator. -/
  exp : List ℕ
  /-- The packed numerators. -/
  num : List ℕ

/-- The row with the unpacked numerators. -/
def PRow.red (r : PRow) : RedRow := ⟨r.con, r.exp, r.num.map polyOfNat⟩

/-- The unpacked product. -/
def unpack (u : PEnt × PRow) : Ent × RedRow := (u.1.ent, u.2.red)

/-- Adds the products of entries and rows, times the common denominator `K * mon F E`, to the row
`u`. A product with the entry zero is not read. -/
noncomputable def sumN (X Y M N : ℕ) (F : List Po) (K : ℕ) (E : List ℕ)
    (l : List (PEnt × PRow)) : List Po → (List Po → Bool) → Bool :=
  List.rec (motive := fun _ => List Po → (List Po → Bool) → Bool) (fun u c => c u)
    (fun a _ ih u c => cif Nat.beq a.1.num (nat_lit 0) then ih u c else
      Bool.and (pieceOk K E (unpack a)) (loadN X Y M N a.1.num fun p =>
        force (Nat.div K (Nat.mul a.1.con a.2.con)) fun k => mulK M p (.nat k) fun p =>
        monK M F (subE (subE E a.1.exp) a.2.exp) (.nat (nat_lit 1)) fun q => mulK M p q fun q =>
        mapK (loadN X Y M N) a.2.num fun r => axpyK M q r u fun u => ih u c)) l

/-- **The check** `stepK` for packed data. -/
noncomputable def stepN (W D J : ℕ) (F : List (List (List ℤ))) (K : ℕ) (E : List ℕ)
    (l : List (PEnt × PRow)) (j : List ℕ) : Bool :=
  force (Nat.succ (Nat.shiftLeft (nat_lit 1) W)) fun X => force (Nat.mul W D) fun S =>
  force (Nat.shiftLeft (nat_lit 1) S) fun Y =>
  force (Nat.shiftLeft (nat_lit 1) (Nat.mul S J)) fun M => force (Nat.sub M (nat_lit 1)) fun N =>
  mapK (loadK X Y M N) F fun F =>
  sumN X Y M N F K E l [] fun u => testK S D (Nat.pred X) j u

variable {F : List (List (List ℤ))} {K : ℕ} {E : List ℕ}

/-- The value of a piece, where a product with the entry zero is left out. -/
noncomputable def termN (F : List (List (List ℤ))) (K : ℕ) (E : List ℕ) (b : ℕ) (t s : ℝ)
    (a : PEnt × PRow) : ℝ :=
  if a.1.num = 0 then 0 else (pieceOf K E (unpack a)).val F b t s

theorem loadN_list {W D J : ℕ} (l : List ℕ) (c : List Po → Bool)
    (h : mapK (loadN (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1)) l c =
      true) : ∃ u, c u = true ∧ RowRp W D J u fun b => pv ((l.map polyOfNat).getD b []) := by
  obtain ⟨u, h1, h2⟩ := mapK_ok (S := fun q x => Rp W D J q (pv (polyOfNat x)))
    (fun a _ c h => loadN_ok a c h) c h
  have h3 : List.Forall₂ (fun q p => Rp W D J q (pv p)) u (l.map polyOfNat) := by
    simpa [List.forall₂_map_right_iff] using h2
  exact ⟨u, h1, fun b => forall₂_getD h3 Rp.zero b⟩

theorem sumN_ok {W D J : ℕ} {Fq : List Po}
    (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) : ∀ (l : List (PEnt × PRow))
    {u : List Po} {h : ℕ → ℝ → ℝ → ℝ}, RowRp W D J u h → ∀ c,
      sumN (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq K E l u c = true →
        (∀ a ∈ l, a.1.num ≠ 0 → pieceOk K E (unpack a) = true) ∧ ∃ v, c v = true ∧
          RowRp W D J v fun b t s => h b t s + (l.map (termN F K E b t s)).sum
  | [], u, h, hu, c, H => ⟨by simp, u, H, fun b => (hu b).of_eq fun t s => by simp⟩
  | a :: l, u, h, hu, c, H => by
    rcases QED.DimReg.GaussCert.cond_true H with ⟨h0, H'⟩ | ⟨h0, H'⟩
    · have h0 := Nat.eq_of_beq_eq_true h0
      obtain ⟨h1, w, h2, hw⟩ := sumN_ok hF l hu _ H'
      refine ⟨List.forall_mem_cons.2 ⟨fun h => absurd h0 h, h1⟩, w, h2, fun b =>
        (hw b).of_eq fun t s => ?_⟩
      simp [termN, h0]
    · have h0 : a.1.num ≠ 0 := Nat.ne_of_beq_eq_false h0
      rw [Bool.and_eq_true] at H'
      obtain ⟨hp, H'⟩ := H'
      obtain ⟨p, H', h1⟩ := loadN_ok _ _ H'
      rw [force_eq] at H'
      obtain ⟨p', H', h2⟩ := mulK_ok h1 (nat_ok _) _ H'
      obtain ⟨q, H', h3⟩ := monK_ok hF _ (nat_ok _) _ H'
      obtain ⟨g, H', hg⟩ := mulK_ok h2 h3 _ H'
      obtain ⟨r, H', hr⟩ := loadN_list _ _ H'
      obtain ⟨v, H', hv⟩ := axpyK_ok hg _ _ hr hu _ H'
      obtain ⟨h4, w, h5, hw⟩ := sumN_ok hF l hv _ H'
      refine ⟨List.forall_mem_cons.2 ⟨fun _ => hp, h4⟩, w, h5, fun b =>
        (hw b).of_eq fun t s => ?_⟩
      simp only [Pi.add_apply, Pi.mul_apply, List.map_cons, List.sum_cons, termN, h0, ite_false,
        Piece.val, pieceOf, unpack, PEnt.ent, PRow.red]
      change _ + _ * ((K / (a.1.con * a.2.con) : ℕ) : ℝ) * (((1 : ℕ) : ℝ) * _) * _ + _ = _
      push_cast
      ring

/-- **What the check proves.** -/
theorem stepN_ok {W D J : ℕ} {l : List (PEnt × PRow)} {j : List ℕ}
    (h : stepN W D J F K E l j = true) (hK : K ≠ 0) (hj : ∀ i ∈ j, i ≤ J) {m : ℕ}
    (hm : m < j.length) : ∃ g : List (ℕ × ℕ × ℤ), ∀ t s, mon F E t s ≠ 0 →
      ((l.map unpack).map fun u => u.1.val F t s * u.2.val F m t s).sum =
        t ^ j.getD m 0 * evL g (s - 1) t / (K * mon F E t s) := by
  simp only [stepN, force_eq] at h
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, Nat.sub_eq,
    Nat.succ_eq_add_one] at h
  obtain ⟨F', h, hF⟩ := mapK_ok (S := fun q p => Rp W D J q (pv p))
    (fun a _ c h => loadK_ok a c h) _ h
  obtain ⟨hp, v, h, hv⟩ := sumN_ok hF l (h := fun _ => 0) (u := [])
    (fun b => by simpa using Rp.zero) _ h
  obtain ⟨g, hg⟩ := testK_ok h hv hj m hm
  refine ⟨g, fun t s h0 => ?_⟩
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  rw [eq_div_iff (mul_ne_zero hK' h0), ← hg t s, mul_comm, ← List.sum_map_mul_left, List.map_map]
  simp only [Pi.zero_apply, zero_add]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  by_cases h1 : a.1.num = 0
  · have h2 : (unpack a).1.num = [] := by rw [unpack, PEnt.ent, h1]; rfl
    simp [termN, h1, Ent.val, h2]
  · rw [termN, ite_eq_right h1]
    exact (pieceOf_val (hp a ha h1) hK h0 m).symm

variable {S : Finset ℝ} {G : List (List (List ℤ))}

/-- **The order from the check**, as `stepK_bigO`. -/
theorem stepN_bigO (hG : Factors S G) {W D J : ℕ} {l : List (PEnt × PRow)} {j : List ℕ}
    (h : stepN W D J (tee :: G) K E l j = true) (hK : K ≠ 0) (hj : ∀ i ∈ j, i ≤ J) {m : ℕ}
    (hm : m < j.length) {n : ℕ} (hn : E.headD 0 + n = j.getD m 0) :
    BigO S n fun d T => ((l.map unpack).map fun u => u.1.val (tee :: G) (d - 4) T *
      u.2.val (tee :: G) m (d - 4) T).sum := by
  obtain ⟨g, hg⟩ := stepN_ok h hK hj hm
  exact bigO_of_identity hG hK hg hn

end QED.FourLoop.SetThree.Num

end
