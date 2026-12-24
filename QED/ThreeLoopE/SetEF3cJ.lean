/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.JetCertRows
public import QED.DimReg.LineParents
public import QED.ThreeLoopE.SetECertF3cFamily
public import QED.ThreeLoopE.SetEF3cJet9
import QED.ThreeLoopE.SetEF3cValUnit

/-!
# The value function of `f3c`

`f3cJ` is the value of the integrals of `f3c` at integer labels: the continued Lee–Pomeransky
integral in the Minkowski sign, on the lines 1–8 if the ninth power is nonpositive, and on the
lines 1, 2, 4–9 if the ninth power is positive and the third one nonpositive. At the other labels,
which the certificates do not use, it is `0` by convention.

* `f3cJ_of_ninth`: the value at labels with nonpositive ninth power.
* `f3cJ_of_third`: the value at labels with nonpositive third power. At the labels where both
  powers are nonpositive, the two parents agree.
* `f3cJ_ibpHoldsAt`: the integration-by-parts relations at these labels.
* `f3cJ_eq_zero`: the scaleless sectors, at every label.
-/

public section

open Complex QED.Algebra.IBPCert QED.DimReg QED.DimReg.F3cJet QED.DimReg.LineCont
open QED.ThreeLoopE.SetECert
open QED.DimReg.Sector QED.DimReg.ThreeLoop QED.Algebra.IBPCert.Sector
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- **The value function of `f3c`.** -/
@[expose] noncomputable def f3cJ : (Fin f3c.nProp → ℤ) → ℂ → ℂ := fun n d =>
  if vecGet n 8 ≤ 0 then f3cSplit9.jet.certVal n d
  else if vecGet n 2 ≤ 0 then f3cPSplit9.jet.certVal n d else 0

/-- At labels with nonpositive ninth power `f3cJ` is the value over the lines 1–8. -/
theorem f3cJ_of_ninth {n : Fin f3c.nProp → ℤ} (h : vecGet n 8 ≤ 0) (d : ℂ) :
    f3cJ n d = f3cSplit9.jet.certVal n d := ite_eq_left h

/-! ### The two parents -/

private theorem common_terms : ∀ i : Fin 7,
    (f3cFacet.toLineFamily.commonTerms 2 i).Perm (f3cPFacet.toLineFamily.commonTerms 7 i) := by
  change ∀ i : Fin 7,
    (((ZPoly.toML (jetRaise ((2 : Fin 8).succAbove i) (ZPoly.ofN f3cFacetG)) : MonoList 8).filter
      fun t => t.2 2 = 0).map fun t => (t.1, t.2 ∘ (2 : Fin 8).succAbove)).Perm
    (((ZPoly.toML (jetRaise ((7 : Fin 8).succAbove i) (ZPoly.ofN f3cPFacetG)) : MonoList 8).filter
      fun t => t.2 7 = 0).map fun t => (t.1, t.2 ∘ (7 : Fin 8).succAbove))
  decide +kernel

private theorem common_face (x : Fin 7 → ℝ) :
    f3cFacetG.eval (mellinZeroExtend (2 : Fin 8).succAboveEmb x) =
      f3cPFacetG.eval (mellinZeroExtend (7 : Fin 8).succAboveEmb x) := by
  rw [← ZPoly.eval_ofN, ← ZPoly.eval_ofN, jetFacePoly_eval, jetFacePoly_eval]
  exact ZPoly.eval_eq_of_isZeroB (by decide +kernel) x

private theorem common_Lp : f3cFacet.toLineFamily.Lp = f3cPFacet.toLineFamily.Lp := rfl

private theorem common_G : f3cFacet.toLineFamily.S.G = f3cFacetG := rfl

private theorem common_G' : f3cPFacet.toLineFamily.S.G = f3cPFacetG := rfl

private theorem common_active : ∀ j : Fin 8, 0 < toVec 8 [1, 1, 0, 1, 1, 1, 1, 1] j ↔ j ≠ 2 := by
  decide

private theorem common_basis : lineFaceBasisOk 8 f3cFacetG
    (lineFaceActive 8 [1, 1, 0, 1, 1, 1, 1, 1])
    [(0, [-1, -1, 0, -1, -2, -1, -1, -1]), (1, [0, 0, 0, 0, 0, 0, 0, 1]),
      (2, [0, 0, 0, 0, 0, 0, 1, 0]), (3, [0, 0, 0, 0, 1, 1, 0, 0]),
      (4, [0, 0, 0, 0, 1, 0, 0, 0]), (18, [0, 0, 0, 1, 0, 0, 0, 0]),
      (59, [0, 1, 0, 0, 0, 0, 0, 0]), (104, [1, 0, 0, 0, 0, 0, 0, 0])] = true := by
  decide +kernel

private theorem common_lin : ∀ j ∉ Set.range (2 : Fin 8).succAboveEmb, ∃ t ∈ f3cFacetG,
    0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range (2 : Fin 8).succAboveEmb, i ≠ j → t.1.getD i 0 = 0 :=
  lineFace_linear_witness (q := [1, 1, 0, 1, 1, 1, 1, 1]) (by decide +kernel) _
    fun j => by simp [common_active]

private theorem common_lin' : ∀ j ∉ Set.range (7 : Fin 8).succAboveEmb, ∃ t ∈ f3cPFacetG,
    0 < t.2 ∧ t.1.getD j 0 = 1 ∧
      ∀ i ∉ Set.range (7 : Fin 8).succAboveEmb, i ≠ j → t.1.getD i 0 = 0 :=
  lineFace_linear_witness (q := [1, 1, 1, 1, 1, 1, 1, 0]) (by decide +kernel) _
    fun j => by
      have h : ∀ j : Fin 8, 0 < toVec 8 [1, 1, 1, 1, 1, 1, 1, 0] j ↔ j ≠ 7 := by decide
      simp [h]

private theorem common_val (n : Fin 7 → ℤ) (d : ℂ) (hd : Irr d) :
    f3cFacet.toLineFamily.val (zeroAt 2 n) d = f3cPFacet.toLineFamily.val (zeroAt 7 n) d :=
  LineFamily.val_eq_of_common (N := 7) _ _ common_Lp 2 7 common_terms (fun n hn _ hd =>
    LineFamily.val_pos_of_common (N := 7) _ _ common_Lp 2 7 common_G common_G' common_face
      common_active common_basis common_lin common_lin' n hn hd) n hd

/-- **At labels with nonpositive third power `f3cJ` is the value over the lines 1, 2, 4–9.** If the
ninth power is nonpositive too, this is the agreement of the two parents. -/
theorem f3cJ_of_third {n : Fin f3c.nProp → ℤ} (h : vecGet n 2 ≤ 0) {d : ℂ} (hd : Irr d) :
    f3cJ n d = f3cPSplit9.jet.certVal n d := by
  by_cases h8 : vecGet n 8 ≤ 0
  · rw [f3cJ_of_ninth h8]
    exact congrArg ((-1) ^ (∑ b, n b) * ·) (JetFamily.jetVal_eq_of_common (N := 7)
      f3cSplit9.jet f3cPSplit9.jet rfl rfl 2 7
      (by decide) (by decide) (by decide) common_val h h8 hd)
  · rw [f3cJ, ite_eq_right h8, ite_eq_left h]

/-! ### The integration-by-parts relations -/

private theorem ibp00 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 0 0 = true := by decide +kernel

private theorem ibp01 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 0 1 = true := by decide +kernel

private theorem ibp02 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 0 2 = true := by decide +kernel

private theorem ibp03 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 0 3 = true := by decide +kernel

private theorem ibp10 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 1 0 = true := by decide +kernel

private theorem ibp11 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 1 1 = true := by decide +kernel

private theorem ibp12 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 1 2 = true := by decide +kernel

private theorem ibp13 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 1 3 = true := by decide +kernel

private theorem ibp20 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 2 0 = true := by decide +kernel

private theorem ibp21 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 2 1 = true := by decide +kernel

private theorem ibp22 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 2 2 = true := by decide +kernel

private theorem ibp23 : jetIbpRow f3c 4 (f3cU9 ++ f3cΦ9) 2 3 = true := by decide +kernel

private theorem ibp : ∀ i < f3c.nLoop, jetIbpOk f3c 4 (f3cU9 ++ f3cΦ9) i = true :=
  jetIbpOk_of_rows fun i hi j hj => match i, j, hi, hj with
  | 0, 0, _, _ => ibp00
  | 0, 1, _, _ => ibp01
  | 0, 2, _, _ => ibp02
  | 0, 3, _, _ => ibp03
  | 1, 0, _, _ => ibp10
  | 1, 1, _, _ => ibp11
  | 1, 2, _, _ => ibp12
  | 1, 3, _, _ => ibp13
  | 2, 0, _, _ => ibp20
  | 2, 1, _, _ => ibp21
  | 2, 2, _, _ => ibp22
  | 2, 3, _, _ => ibp23
  | _ + 3, _, h, _ => absurd h (by change ¬ _ < 3; omega)
  | _, _ + 4, _, h => absurd h (by change ¬ _ < 4; omega)

/-- A function that is `certVal` at the labels nonpositive off the face has the same relations. -/
private theorem ibpHoldsAt_congr (A : JetFamily 8 f3c.nProp) {I : (Fin f3c.nProp → ℤ) → ℂ → ℂ}
    {d : ℂ} (hI : ∀ n, A.Off n → I n d = A.certVal n d) {i j : ℕ} (hi : i < f3c.nLoop)
    (hj : j < f3c.nMom) {n : Fin f3c.nProp → ℤ} (hn : A.Off n)
    (h : f3c.IBPHoldsAt A.certVal d i j n) : f3c.IBPHoldsAt I d i j n := by
  have hij := List.all_eq_true.1 (ibp i hi) j (List.mem_range.2 hj)
  rw [Bool.and_eq_true] at hij
  unfold Family.IBPHoldsAt at h ⊢
  rw [eq_of_termsEq hij.1, List.map_map] at h ⊢
  rw [← h]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp only [Function.comp_apply, JetFamily.jetTerm_lab]
  rcases t with _ | ⟨c, a, b⟩
  · exact congrArg _ (hI n hn)
  · rcases A.off_add_or hn a with h1 | h1
    · refine congrArg _ (hI _ ?_)
      cases b with
      | none => exact h1
      | some b => exact A.off_sub_single h1 b
    · have h0 : (n a : ℂ) = 0 := by
        have := h1 0
        simpa [JetFamily.nuAll] using this
      have hc : (jetTerm (some (c, a, b))).coeff d n = 0 := by
        cases b <;> simp [jetTerm, Term.coeff, vecGet, h0]
      rw [hc, zero_mul, zero_mul]

private theorem off_iff (n : Fin f3c.nProp → ℤ) : f3cSplit9.jet.Off n ↔ vecGet n 8 ≤ 0 := by
  have h : ∀ b : Fin 9, b ∉ Set.range f3cSplit9.g ↔ b = 8 := by decide +kernel
  exact ⟨fun hn => hn 8 ((h 8).2 rfl), fun hn b hb => (h b).1 hb ▸ hn⟩

private theorem offP_iff (n : Fin f3c.nProp → ℤ) : f3cPSplit9.jet.Off n ↔ vecGet n 2 ≤ 0 := by
  have h : ∀ b : Fin 9, b ∉ Set.range f3cPSplit9.g ↔ b = 2 := by decide +kernel
  exact ⟨fun hn => hn 2 ((h 2).2 rfl), fun hn b hb => (h b).1 hb ▸ hn⟩

private theorem ibpA {i j : ℕ} (hi : i < f3c.nLoop) (hj : j < f3c.nMom)
    {n : Fin f3c.nProp → ℤ} (hn : f3cSplit9.jet.Off n) {d : ℂ} (hd : Irr d) :
    f3c.IBPHoldsAt f3cSplit9.jet.certVal d i j n :=
  JetFamily.certVal_ibpHoldsAt (F := f3c) f3cSplit9.jet (P := f3cU9 ++ f3cΦ9) ibp rfl rfl hi hj
    hn hd

private theorem ibpB {i j : ℕ} (hi : i < f3c.nLoop) (hj : j < f3c.nMom)
    {n : Fin f3c.nProp → ℤ} (hn : f3cPSplit9.jet.Off n) {d : ℂ} (hd : Irr d) :
    f3c.IBPHoldsAt f3cPSplit9.jet.certVal d i j n :=
  JetFamily.certVal_ibpHoldsAt (F := f3c) f3cPSplit9.jet (P := f3cU9 ++ f3cΦ9) ibp rfl rfl hi hj
    hn hd

/-- **The integration-by-parts relations of `f3cJ`** at the labels with nonpositive ninth or third
power. -/
theorem f3cJ_ibpHoldsAt {i j : ℕ} (hi : i < f3c.nLoop) (hj : j < f3c.nMom)
    {n : Fin f3c.nProp → ℤ} (h : vecGet n 8 ≤ 0 ∨ vecGet n 2 ≤ 0) {d : ℂ} (hd : Irr d) :
    f3c.IBPHoldsAt f3cJ d i j n := by
  rcases h with h | h
  · exact ibpHoldsAt_congr f3cSplit9.jet (fun m hm => f3cJ_of_ninth ((off_iff m).1 hm) d) hi hj
      ((off_iff n).2 h) (ibpA hi hj ((off_iff n).2 h) hd)
  · exact ibpHoldsAt_congr f3cPSplit9.jet (fun m hm => f3cJ_of_third ((offP_iff m).1 hm) hd) hi hj
      ((offP_iff n).2 h) (ibpB hi hj ((offP_iff n).2 h) hd)

/-! ### Scaleless sectors -/

private theorem zero_ok : jetZeroOk f3c 4 f3cSplit9.jet.g f3cFacetG = true := by
  change jetZeroOk f3c 4 f3cSplit9.g f3cFacetG = true
  decide +kernel

/-- Weights for the scaleless sectors over the lines 1, 2, 4–9: one line, or the lines 1, 2, 9. -/
private def f3cPWeights : List (List ℤ × ℤ) :=
  ([1, 1, 0, 0, 0, 0, 0, 1], 2) ::
    (List.range 8).map fun c => ((List.range 8).map fun b => if b = c then 1 else 0, 1)

private theorem zeroP_ok : ∀ S ∈ f3c.zeroSectors, 8 ∉ S → ∃ w ∈ f3cPWeights, w.2 ≠ 0 ∧
    jetWeight 8 4 f3cPFacetG (((List.finRange 8).filter fun a =>
      S.contains (f3cPSplit9.g a : ℕ)).map Fin.val) w.1 w.2 = true := by
  decide +kernel

/-- **The scaleless sectors of `f3c`** vanish. -/
theorem f3cJ_eq_zero {n : Fin f3c.nProp → ℤ} {S : List ℕ} (hS : S ∈ f3c.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : f3cJ n d = 0 := by
  by_cases h8 : vecGet n 8 ≤ 0
  · rw [f3cJ_of_ninth h8]
    exact JetFamily.certVal_eq_zero (F := f3c) f3cSplit9.jet rfl (G := f3cFacetG) rfl
      (fun _ _ => rfl) zero_ok hS hν hd
  by_cases h2 : vecGet n 2 ≤ 0
  swap
  · rw [f3cJ, ite_eq_right h8, ite_eq_right h2]
  obtain ⟨w, -, hw, hc⟩ := zeroP_ok S hS fun h => h8 (hν 8 h)
  let S' : Finset (Fin 8) := Finset.univ.filter fun a => S.contains (f3cPSplit9.g a : ℕ) = true
  have hc' : jetWeight 8 4 f3cPFacetG (S'.toList.map Fin.val) w.1 w.2 = true := by
    unfold jetWeight at hc ⊢
    rw [List.all_eq_true] at hc ⊢
    intro t ht
    have h1 := hc t ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and] at h1 ⊢
    refine ⟨h1.1.imp id ?_, h1.2⟩
    rintro ⟨_, ⟨a, ha, rfl⟩, h2⟩
    exact ⟨a, ⟨a, by simpa [S'] using ha, rfl⟩, h2⟩
  rw [f3cJ_of_third h2 hd]
  refine mul_eq_zero_of_right _ (JetFamily.jetVal_eq_zero f3cPSplit9.jet S'
    (val_eq_zero_of_jetWeight f3cPFacet.toLineFamily f3cPFacetG rfl (fun _ _ => rfl) S' w.1 w.2
      hw hc') (fun a ha => ?_) hd)
  have h := hν (f3cPSplit9.g a) (by simpa [S'] using ha)
  have h' : vecGet n (f3cPSplit9.g a) = n (f3cPSplit9.g a) := dite_eq_left (f3cPSplit9.g a).isLt
  exact h'.symm.trans_le h

end QED.ThreeLoopE
