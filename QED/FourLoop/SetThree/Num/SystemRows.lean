/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.PackedLoad
import Mathlib.Tactic.Ring

/-!
# The identities of a closed system, some rows at a time

`systemK` checks the identities `C' + C D = B C + R` for all rows in one computation, and reads the
polynomials from lists. `systemN` checks the rows in a given list and reads the numerators of
`C`, `D` and `B` from the packed numbers, so that the check of a large system can be divided.

* `systemN_ok`: what the check proves for each row in the list.
* `SystemHolds`: the statement for all rows; `systemHolds_of_systemK` gets it from `systemK`.
-/

@[expose] public section

open QED.Algebra.CompactCert QED.DimReg.GaussCert
open QED.FourLoop.QuenchedLoop.Num.Red

namespace QED.FourLoop.SetThree.Num

/-- The remainders of the row `i` have the orders `j` in `t`: the numerator of each is a power of
`t` times a polynomial. -/
def RowHolds (A : Sys) (n m : ℕ) (j : List ℕ) (i : ℕ) : Prop :=
  ∀ b < j.length, ∃ l : List (ℕ × ℕ × ℤ), ∀ t s,
    A.rem n m i b t s = t ^ j.getD b 0 * evL l (s - 1) t

/-- All denominators of `D` divide the common one, and all rows of remainders have the orders `j`
in `t`. -/
def SystemHolds (A : Sys) (n m : ℕ) (j : List ℕ) : Prop :=
  (∀ r ∈ A.dm, ∀ E ∈ r, E.ok A.dk A.de = true) ∧ ∀ i < n, RowHolds A n m j i

theorem systemHolds_of_systemK {W D J n m : ℕ} {A : Sys} {j : List ℕ}
    (h : systemK W D J n m A j = true) (hj : ∀ i ∈ j, i ≤ J) : SystemHolds A n m j :=
  systemK_ok h hj

/-- The identity for one row. `u` and `b` are the packed rows of `C` and `B`. -/
noncomputable def rowN (X Y M N S D n m : ℕ) (A : Sys) (j : List ℕ) (F : List Po) (δ q q' : Po)
    (Ds Us : List (List Po)) (u b : List ℕ) (i : ℕ) : Bool :=
  monK M F (nth [] A.be i) (.nat (nth (nat_lit 0) A.bk i)) fun e =>
  mulK M e δ fun eδ => mulK M eδ q fun c₁ => mulK M eδ q' fun c₂ => negK N c₂ fun c₂ =>
  mulK M e q fun c₃ => mulK M δ q fun c₄ => negK N c₄ fun c₄ =>
  mapK (loadD X Y M N) u fun u' => mapK (loadN X Y M N) b fun b =>
  axpyK M c₁ u' [] fun a => axpyK M c₂ (nth [] Us i) a fun a =>
  sumK M c₃ (nth [] Us i) Ds m a fun a => sumK M c₄ b Us n a fun a => testK S D (Nat.pred X) j a

/-- **The check of the rows `rows` of a system.** `U`, `V` and `B` are the
packed matrices `C`, `D` and `B`. -/
noncomputable def systemN (W D J n m : ℕ) (A : Sys) (U : List (List ℕ)) (V : List (List PEnt))
    (B : List (List ℕ)) (j rows : List ℕ) : Bool :=
  force (Nat.succ (Nat.shiftLeft (nat_lit 1) W)) fun X => force (Nat.mul W D) fun S =>
  force (Nat.shiftLeft (nat_lit 1) S) fun Y =>
  force (Nat.shiftLeft (nat_lit 1) (Nat.mul S J)) fun M => force (Nat.sub M (nat_lit 1)) fun N =>
  mapK (loadK X Y M N) A.F fun F =>
  monK M F A.de (.nat A.dk) fun δ => monK M F A.qe (.nat A.qk) fun q =>
  loadK X Y M N (dS A.q) fun q' =>
  mapK (mapK (entN X Y M N F A.dk A.de)) V fun Ds =>
  mapK (mapK (loadN X Y M N)) U fun Us =>
  List.rec (motive := fun _ => Bool) true (fun i _ ih => Bool.and
    (rowN X Y M N S D n m A j F δ q q' Ds Us (nth [] U i) (nth [] B i) i) ih) rows

section

variable {W D J : ℕ}

theorem loadN_row (l : List ℕ) (c : List Po → Bool)
    (h : mapK (loadN (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1)) l c =
      true) : ∃ u, c u = true ∧ RowRp W D J u fun b => pv ((l.map polyOfNat).getD b []) := by
  obtain ⟨u, h1, h2⟩ := mapK_ok (S := fun q x => Rp W D J q (pv (polyOfNat x)))
    (fun a _ c h => loadN_ok a c h) c h
  have h3 : List.Forall₂ (fun q p => Rp W D J q (pv p)) u (l.map polyOfNat) := by
    simpa [List.forall₂_map_right_iff] using h2
  exact ⟨u, h1, fun b => forall₂_getD h3 Rp.zero b⟩

theorem loadD_row (l : List ℕ) (c : List Po → Bool)
    (h : mapK (loadD (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1)) l c =
      true) :
    ∃ u, c u = true ∧ RowRp W D J u fun b => pv (dS ((l.map polyOfNat).getD b [])) := by
  obtain ⟨u, h1, h2⟩ := mapK_ok (S := fun q x => Rp W D J q (pv (dS (polyOfNat x))))
    (fun a _ c h => loadD_ok a c h) c h
  have h3 : List.Forall₂ (fun q p => Rp W D J q (pv (dS p))) u (l.map polyOfNat) := by
    simpa [List.forall₂_map_right_iff] using h2
  exact ⟨u, h1, fun b => forall₂_getD h3 Rp.zero b⟩

theorem loadN_mat (l : List (List ℕ)) (c : List (List Po) → Bool)
    (h : mapK (mapK (loadN (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1))) l
      c = true) : ∃ u, c u = true ∧ ∀ i, RowRp W D J (u.getD i []) fun b =>
        pv (((l.getD i []).map polyOfNat).getD b []) := by
  obtain ⟨u, h1, h2⟩ := mapK_ok
    (S := fun q p => RowRp W D J q fun b => pv ((p.map polyOfNat).getD b []))
    (fun a _ c h => loadN_row a c h) c h
  exact ⟨u, h1, fun i => forall₂_getD h2
    (fun b => Rp.of_eq (by simpa using Rp.zero) fun t s => by simp) i⟩

theorem getD_unpack {A : List (List (List (List ℤ)))} {U : List (List ℕ)}
    (h : A = U.map (List.map polyOfNat)) (i : ℕ) :
    A.getD i [] = (U.getD i []).map polyOfNat := by
  subst h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases U[i]? <;> rfl

theorem rowN_ok {n m : ℕ} {A : Sys} {j : List ℕ} {F : List Po} {δ q q' : Po}
    {Ds Us : List (List Po)} {u₀ b₀ : List ℕ} {i : ℕ}
    (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) F A.F)
    (hδ : Rp W D J δ ((fun _ _ => (A.dk : ℝ)) * mon A.F A.de))
    (hq : Rp W D J q ((fun _ _ => (A.qk : ℝ)) * mon A.F A.qe)) (hq' : Rp W D J q' (pv (dS A.q)))
    (hD : ∀ i, RowRp W D J (Ds.getD i []) fun b => ((A.dm.getD i []).getD b .o).cof A.F A.dk A.de)
    (hU : ∀ i, RowRp W D J (Us.getD i []) fun b => pv ((A.U.getD i []).getD b []))
    (hu₀ : A.U.getD i [] = u₀.map polyOfNat) (hb₀ : A.bm.getD i [] = b₀.map polyOfNat)
    (hj : ∀ i ∈ j, i ≤ J)
    (h : rowN (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) (W * D) D n m A j F
      δ q q' Ds Us u₀ b₀ i = true) : RowHolds A n m j i := by
  rw [rowN, nth_eq, nth_eq, nth_eq] at h
  obtain ⟨e, h, he⟩ := monK_ok hF _ (nat_ok _) _ h
  obtain ⟨eδ, h, heδ⟩ := mulK_ok he hδ _ h
  obtain ⟨c₁, h, h1⟩ := mulK_ok heδ hq _ h
  obtain ⟨c₂, h, h2⟩ := mulK_ok heδ hq' _ h
  obtain ⟨c₂', h, h2'⟩ := negK_ok h2 _ h
  obtain ⟨c₃, h, h3⟩ := mulK_ok he hq _ h
  obtain ⟨c₄, h, h4⟩ := mulK_ok hδ hq _ h
  obtain ⟨c₄', h, h4'⟩ := negK_ok h4 _ h
  obtain ⟨u', h, hu⟩ := loadD_row _ _ h
  obtain ⟨b, h, hb⟩ := loadN_row _ _ h
  rw [← hu₀] at hu
  rw [← hb₀] at hb
  obtain ⟨a₁, h, ha₁⟩ := axpyK_ok h1 _ _ (h := fun _ => 0) hu (fun b => by simpa using Rp.zero) _ h
  obtain ⟨a₂, h, ha₂⟩ := axpyK_ok h2' _ _ (hU i) ha₁ _ h
  obtain ⟨a₃, h, ha₃⟩ := sumK_ok h3 (hU i) hD m ha₂ _ h
  obtain ⟨a₄, h, ha₄⟩ := sumK_ok h4' hb hU n ha₃ _ h
  intro b hb'
  obtain ⟨l, hl⟩ := testK_ok h ha₄ hj b hb'
  refine ⟨l, fun t s => ?_⟩
  rw [← hl, Sys.rem]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Finset.sum_apply, Pi.zero_apply, neg_mul,
    Finset.sum_neg_distrib]
  ring

theorem entN_mat {Fq : List Po} {F : List (List (List ℤ))}
    (hF : List.Forall₂ (fun q f => Rp W D J q (pv f)) Fq F) (k : ℕ) (e : List ℕ)
    {l : List (List Ent)} {V : List (List PEnt)} (hV : l = V.map (List.map PEnt.ent))
    (c : List (List Po) → Bool)
    (h : mapK (mapK (entN (2 ^ W + 1) (2 ^ (W * D)) (2 ^ (W * D * J)) (2 ^ (W * D * J) - 1) Fq
      k e)) V c = true) :
    ∃ u, c u = true ∧ (∀ i, RowRp W D J (u.getD i []) fun b =>
      ((l.getD i []).getD b .o).cof F k e) ∧ ∀ r ∈ l, ∀ E ∈ r, E.ok k e = true := by
  subst hV
  obtain ⟨u, h1, h2⟩ := mapK_ok (S := fun q (r : List PEnt) =>
      (RowRp W D J q fun b => ((r.map PEnt.ent).getD b .o).cof F k e) ∧
        ∀ E ∈ r.map PEnt.ent, E.ok k e = true)
    (fun r _ c h => by
      obtain ⟨u, h1, h2⟩ := mapK_ok (fun E _ c h => entN_ok hF k e E c h) c h
      have h3 : List.Forall₂ (fun q (E : Ent) => Rp W D J q (E.cof F k e) ∧ E.ok k e = true) u
          (r.map PEnt.ent) := by simpa [List.forall₂_map_right_iff] using h2
      refine ⟨u, h1, fun b => forall₂_getD (h3.imp fun _ _ h => h.1)
        (by rw [Ent.cof_o]; exact Rp.zero) b, fun E hE => ?_⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hE
      have h4 := List.forall₂_iff_get.1 h3
      exact (h4.2 n (h4.1 ▸ hn) hn).2) c h
  have h3 : List.Forall₂ (fun q (r : List Ent) =>
      (RowRp W D J q fun b => (r.getD b .o).cof F k e) ∧ ∀ E ∈ r, E.ok k e = true) u
        (V.map (List.map PEnt.ent)) := by simpa [List.forall₂_map_right_iff] using h2
  refine ⟨u, h1, fun i => forall₂_getD (h3.imp fun _ _ h => h.1)
    (fun b => by simpa [Ent.cof_o] using Rp.zero) i, fun r hr => ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hr
  have h4 := List.forall₂_iff_get.1 h3
  exact (h4.2 n (h4.1 ▸ hn) hn).2

private theorem all_of_rec {f : ℕ → Bool} : ∀ {l : List ℕ}, List.rec (motive := fun _ => Bool) true
    (fun i _ ih => Bool.and (f i) ih) l = true → ∀ i ∈ l, f i = true
  | [], _, _, hi => absurd hi List.not_mem_nil
  | _ :: _, h, i, hi => by
    have h' := (Bool.and_eq_true _ _).mp h
    rcases List.mem_cons.1 hi with rfl | hi
    · exact h'.1
    · exact all_of_rec h'.2 i hi

/-- **What the check of some rows proves.** -/
theorem systemN_ok {n m : ℕ} {A : Sys} {U B : List (List ℕ)} {V : List (List PEnt)}
    {j rows : List ℕ}
    (h : systemN W D J n m A U V B j rows = true) (hU : A.U = U.map (List.map polyOfNat))
    (hV : A.dm = V.map (List.map PEnt.ent)) (hB : A.bm = B.map (List.map polyOfNat))
    (hj : ∀ i ∈ j, i ≤ J) :
    (∀ r ∈ A.dm, ∀ E ∈ r, E.ok A.dk A.de = true) ∧ ∀ i ∈ rows, RowHolds A n m j i := by
  simp only [systemN, force_eq] at h
  simp only [Nat.shiftLeft_eq', Nat.one_shiftLeft, Nat.mul_eq, Nat.sub_eq,
    Nat.succ_eq_add_one] at h
  obtain ⟨F, h, hF⟩ := mapK_ok (S := fun q p => Rp W D J q (pv p))
    (fun a _ c h => loadK_ok a c h) _ h
  obtain ⟨δ, h, hδ⟩ := monK_ok hF _ (nat_ok _) _ h
  obtain ⟨q, h, hq⟩ := monK_ok hF _ (nat_ok _) _ h
  obtain ⟨q', h, hq'⟩ := loadK_ok _ _ h
  obtain ⟨Ds, h, hD, hE⟩ := entN_mat hF _ _ hV _ h
  obtain ⟨Us, h, hUs⟩ := loadN_mat _ _ h
  refine ⟨hE, fun i hi => ?_⟩
  have h1 := all_of_rec h i hi
  rw [nth_eq, nth_eq] at h1
  exact rowN_ok hF hδ hq hq' hD (fun i => by rw [getD_unpack hU]; exact hUs i)
    (getD_unpack hU i) (getD_unpack hB i) hj h1

end

end QED.FourLoop.SetThree.Num

end
