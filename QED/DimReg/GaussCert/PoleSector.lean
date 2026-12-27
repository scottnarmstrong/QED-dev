/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.GaussCert.PoleCodes

/-!
# The pole orders of all labels of a sector

`ClassCert` collects the tables of one class of faces with their checks, and `FaceTree` is a search
tree for the faces of one sector, each with its class and the order of its lines. If the check
`FaceTree.ok` of the faces has succeeded, then a look-up `FaceTree.bound` for a label with a number
`p` gives the bound of order `p` for the pole of its value at `d = 4`.
-/

@[expose] public section

open QED.DimReg.LineCont QED.DimReg.Sector Filter Topology Asymptotics
open QED.DimReg.LineCont.Pack
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (digit force)

namespace QED.DimReg.GaussCert

/-- The tables of a class of faces with their checks. -/
structure ClassCert (L : ℕ) where
  /-- The number of the lines. -/
  N : ℕ
  /-- The number of the exponents on the face. -/
  a : ℕ
  /-- The exponents on the face. -/
  A : List (List ℕ)
  /-- All exponents, with the total power of the variables off the face. -/
  E' : List (List ℕ)
  /-- The numbers of all exponents. -/
  tE : LineCont.Pack.Tab
  /-- The orders of the labels. -/
  T : LineCont.Pack.Tab
  /-- The check of a label without its table. -/
  R : ℕ → List ℤ → Bool
  /-- The class of the faces. -/
  cls : PoleClass L N A E' R
  /-- The numbers are those of the exponents. -/
  codes : codesOk L N a A E' tE
  /-- The table of the labels is right. -/
  labs : T.all (fun y v => R (v % 8) (decL N y)) = true

/-- A search tree for faces. The key is the set of the lines as a binary number; an entry consists
of the class, the lines in the order of the class, and the other variables. -/
inductive FaceTree (L : ℕ) : Type
  | leaf : FaceTree L
  | node (l : FaceTree L) (key : ℕ) (c : ClassCert L) (gl ol : List ℕ) (r : FaceTree L) :
    FaceTree L

/-- **The check of the faces of a sector** with `M` lines and `K` variables. -/
noncomputable def FaceTree.ok {L : ℕ} (M K : ℕ) (Ds : List (ℕ × ℕ)) (t : FaceTree L) : Bool :=
  FaceTree.rec true (fun _ _ c gl ol _ ih₁ ih₂ => memberK c.tE c.N M c.a Ds gl &&
    (decide (ol = (List.range K).filter fun i => !gl.contains i) && (ih₁ && ih₂))) t

/-- The set of the lines with positive powers, as a binary number. -/
noncomputable def maskK (κ : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun j _ ih => Bool.rec ih
    (Nat.add ih (Nat.pow (nat_lit 2) j)) (Nat.ble (nat_lit 7) (digit κ j))) (List.range 9)

/-- The look-up of a label at a key. -/
noncomputable def FaceTree.look {L : ℕ} (t : FaceTree L) (k κ p m : ℕ) : Bool :=
  FaceTree.rec false (fun _ key c gl ol _ ih₁ ih₂ => Bool.rec (Bool.rec
    (labelK c.N k gl ol c.T κ p) ih₂ (Nat.blt key m)) ih₁ (Nat.blt m key)) t

/-- **The look-up of a label**: `true` if the tables give the order `p` for the label `κ`. -/
noncomputable def FaceTree.bound {L : ℕ} (t : FaceTree L) (k κ p : ℕ) : Bool :=
  force (maskK κ) fun m => t.look k κ p m

/-- A label that has been found belongs to a face that has been checked. -/
theorem FaceTree.exists_of_look {L M K : ℕ} {Ds : List (ℕ × ℕ)} {t : FaceTree L} {k κ p m : ℕ}
    (ht : t.ok M K Ds = true) (h : t.look k κ p m = true) : ∃ (c : ClassCert L) (gl ol : List ℕ),
      memberK c.tE c.N M c.a Ds gl = true ∧
      ol = (List.range K).filter (fun i => !gl.contains i) ∧
      labelK c.N k gl ol c.T κ p = true := by
  induction t with
  | leaf => exact absurd h Bool.false_ne_true
  | node l key c gl ol r ih₁ ih₂ =>
    have h1 : (memberK c.tE c.N M c.a Ds gl &&
      (decide (ol = (List.range K).filter fun i => !gl.contains i) &&
        (l.ok M K Ds && r.ok M K Ds))) = true := ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, h2, h3, h4⟩ := h1
    change Bool.rec (Bool.rec (labelK c.N k gl ol c.T κ p) (r.look k κ p m) (Nat.blt key m))
      (l.look k κ p m) (Nat.blt m key) = true at h
    cases h5 : Nat.blt m key with
    | true => rw [h5] at h; exact ih₁ h3 h
    | false =>
      rw [h5] at h
      cases h6 : Nat.blt key m with
      | true => rw [h6] at h; exact ih₂ h4 h
      | false => rw [h6] at h; exact ⟨c, gl, ol, h1, h2, h⟩

/-- **The order of the pole of a label of a sector from one look-up**, for `d → 4` and locally
uniformly in the parameter `t > 0`. -/
theorem Prob.isBigO_value_of_bound {P : Prob} {k : ℕ} {τ : Tab} {Ds : List (ℕ × ℕ)}
    {t : FaceTree P.L} (hF : ∀ d t : ℝ, Irr d → 0 < t → P.Fine d t k)
    (hτ : τ.fullOk P k = true) (hs : τ.sectorOk ((P.sec k).N + (P.sec k).M) Ds)
    (ht : t.ok (P.sec k).N ((P.sec k).N + (P.sec k).M) Ds = true) {κ p : ℕ}
    (h : t.bound k κ p = true) {l : Filter ℝ} (hl : l ≤ 𝓝 4) (hi : ∀ᶠ d : ℝ in l, Irr d) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    (fun x : ℝ × ℝ => P.value x.1 x.2 κ) =O[l ×ˢ 𝓝 t₀] fun x => (((x.1 : ℂ) - 4)⁻¹) ^ p := by
  rw [FaceTree.bound, force_eq''] at h
  obtain ⟨c, gl, ol, h1, h2, h3⟩ := FaceTree.exists_of_look ht h
  exact P.isBigO_value_of_codes c.cls c.labs hF hτ (Tab.member_of_codes hτ c.codes hs h1) h2 h3 hl
    hi ht₀

end QED.DimReg.GaussCert
end
