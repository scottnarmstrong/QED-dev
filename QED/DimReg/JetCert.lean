/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.DimReg.F3cJetPoly
public import QED.Algebra.IBPCertSectorLocal

/-!
# The values of a jet family as input of an integration-by-parts certificate

`F` is a family of certificates and `A` a jet family in its denominators.

* `JetFamily.certVal`: the value `jetVal` in the Minkowski sign of the certificates.
* `JetFamily.certVal_ibpHoldsAt`: the integration-by-parts relations at labels nonpositive off the
  face, from the check `jetIbpOk` on the polynomial.
* `JetFamily.certVal_eq_zero`: the scaleless sectors, from the check `jetZeroOk`.
* `JetFamily.certVal_local`: the two local hypotheses of `gcert_reduction_at`.
-/

@[expose] public section

open Complex QED.Algebra.IBPCert QED.Algebra.IBPCert.Sector QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.DimReg.F3cJet

variable {N K : ℕ}

/-! ### The checks -/

/-- The terms of the relation `F.template i j`. -/
def jetTerms (F : Family) (i j : ℕ) : List (JetTerm F.nProp) :=
  (if i = j then [(none : JetTerm F.nProp)] else []) ++
  (List.finRange F.nProp).flatMap fun (a : Fin F.nProp) => (List.range F.nMom).flatMap fun w =>
    let g := get2 (F.quad.getD a []) i w + get2 (F.quad.getD a []) w i
    if g = 0 then [] else
      let s := F.spOf j w
      (if -(g * s.2) = 0 then [] else [(some (-(g * s.2), a, none) : JetTerm F.nProp)]) ++
        (List.finRange F.nProp).flatMap fun (b : Fin F.nProp) =>
          if -(g * s.1.getD b 0) = 0 then []
          else [(some (-(g * s.1.getD b 0), a, some b) : JetTerm F.nProp)]

/-- A term as a term of the certificate checker. -/
def jetTerm : JetTerm K → Term
  | none => ⟨[], 0, 2, 0, 0⟩
  | some (c, a, some b) => ⟨Family.shiftVec K a b, 0, 0, a, c⟩
  | some (c, a, none) => ⟨Family.shiftVec K a K, 0, 0, a, c⟩

/-- The checks of the relations `(i, j)`, `j < F.nMom`: `jetTerms` gives the template, and the
relation holds between `P` and its first derivatives. `L` is `Lp`, the number of loops plus one. -/
def jetIbpOk (F : Family) (L : ℕ) (P : ZPoly) (i : ℕ) : Bool :=
  (List.range F.nMom).all fun j =>
    termsEq (F.template i j) ((jetTerms F i j).map jetTerm) &&
      ZPoly.isZeroB ((jetTerms F i j).flatMap fun t => t.zpoly 2 L P)

/-- The check of the scaleless sectors: for each of them a line of the face in which the face
polynomial is homogeneous of degree one. -/
def jetZeroOk (F : Family) (L : ℕ) (g : Fin N → Fin F.nProp) (G : NPoly) : Bool :=
  F.zeroSectors.all fun S => (List.finRange N).any fun c =>
    jetScaleless N L G (((List.finRange N).filter fun a => S.contains (g a : ℕ)).map Fin.val) c

/-- The check that the packed label `c` is nonpositive at the positions `off`. -/
noncomputable def offOk (K B o : ℕ) (off : List ℕ) (c : ℕ) : Bool :=
  off.all fun a => intNonpos ((digL B o K c).getD a 0)

namespace JetFamily

/-! ### The value -/

/-- **The value of a label in the Minkowski sign of the certificates.** -/
noncomputable def certVal (A : JetFamily N K) (n : Fin K → ℤ) (d : ℂ) : ℂ :=
  (-1) ^ (∑ b, n b) * A.jetVal n d

/-- At a nonnegative label the value is, up to the sign, the one of the face. -/
theorem certVal_of_nonneg (A : JetFamily N K) {n : Fin K → ℤ} (h0 : ∀ b, 0 ≤ n b) (d : ℂ) :
    (-1) ^ (∑ b, n b) * A.certVal n d = A.F.val (n ∘ A.g) d := by
  rw [certVal, A.jetVal_of_nonneg h0, ← mul_assoc, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
  norm_num

/-! ### The integration-by-parts relations -/

theorem jetTerm_lab (n : Fin K → ℤ) (t : JetTerm K) : n + toVec K (jetTerm t).shift = t.lab n := by
  have hs (a : Fin K) (b : ℕ) (i : Fin K) : (n + toVec K (Family.shiftVec K a b)) i =
      n i + (if i = a then 1 else 0) - (if (i : ℕ) = b then 1 else 0) := by
    simp only [Pi.add_apply, toVec, Family.shiftVec, getD_range_map_int _ i.isLt, Bool.cond_eq_ite,
      Nat.beq_eq, Fin.ext_iff]
    ring
  funext i
  rcases t with _ | ⟨c, a, _ | b⟩
  · simp [jetTerm, toVec, JetTerm.lab]
  · rw [jetTerm, hs, ite_eq_right i.isLt.ne]
    simp [JetTerm.lab, Pi.single_apply]
  · rw [jetTerm, hs]
    simp [JetTerm.lab, Pi.single_apply, Fin.ext_iff]

theorem certVal_jetTerm (A : JetFamily N K) (n : Fin K → ℤ) (d : ℂ) (t : JetTerm K) :
    (jetTerm t).coeff d n * A.certVal (t.lab n) d =
      (-1) ^ (∑ b, n b) * (t.coef 2 (fun b => (n b : ℂ)) d * A.jetVal (t.lab n) d) := by
  rcases t with _ | ⟨c, a, _ | b⟩
  · rw [JetTerm.lab, certVal]
    simp only [jetTerm, Term.coeff, JetTerm.coef]
    push_cast
    ring
  · have hc : (jetTerm (some (c, a, none))).coeff d n = (c * n a : ℂ) := by
      simp [jetTerm, Term.coeff, vecGet]
    have hs : ∑ b, (n + Pi.single a 1 : Fin K → ℤ) b = ∑ b, n b + 1 := by
      simp [Finset.sum_add_distrib]
    rw [hc, JetTerm.coef, JetTerm.lab, certVal, hs, zpow_add_one₀ (by norm_num)]
    ring
  · have hc : (jetTerm (some (c, a, some b))).coeff d n = (c * n a : ℂ) := by
      simp [jetTerm, Term.coeff, vecGet]
    have hs : ∑ b', (n + Pi.single a 1 - Pi.single b 1 : Fin K → ℤ) b' = ∑ b, n b := by
      simp [Finset.sum_add_distrib]
    rw [hc, JetTerm.coef, JetTerm.lab, certVal, hs]
    ring

/-- **The integration-by-parts relations** at labels nonpositive off the face. -/
theorem certVal_ibpHoldsAt {F : Family} (A : JetFamily N F.nProp) {L : ℕ} {P : ZPoly}
    (h : ∀ i < F.nLoop, jetIbpOk F L P i = true) (hP : A.P = jetPoly F.nProp P)
    (hL : A.F.Lp = L)
    {i j : ℕ} (hi : i < F.nLoop) (hj : j < F.nMom) {n : Fin F.nProp → ℤ} (hn : A.Off n) {d : ℂ}
    (hd : Irr d) : F.IBPHoldsAt A.certVal d i j n := by
  have hij := List.all_eq_true.1 (h i hi) j (List.mem_range.2 hj)
  rw [Bool.and_eq_true] at hij
  have h0 := A.jetVal_ibp 2 (jetTerms F i j)
    (by rw [hP, hL]; exact jetPoly_ibp 2 L P _ hij.2) hn hd
  unfold Family.IBPHoldsAt
  rw [eq_of_termsEq hij.1, List.map_map]
  refine Eq.trans ?_ (mul_eq_zero_of_right ((-1 : ℂ) ^ (∑ b, n b)) h0)
  rw [← list_sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, ← A.certVal_jetTerm n d t, jetTerm_lab]

/-! ### Scaleless sectors -/

/-- **The scaleless sectors vanish** at labels nonpositive off the face. -/
theorem certVal_eq_zero {F : Family} (A : JetFamily N F.nProp) {L : ℕ} (hL : A.F.Lp = L)
    {G : NPoly}
    (hG : A.F.S.G = G) (hG' : ∀ i x, A.F.G' i x = ZPoly.eval (ZPoly.diff i (ZPoly.ofN G)) x)
    (h : jetZeroOk F L A.g G = true) {n : Fin F.nProp → ℤ} {S : List ℕ} (hS : S ∈ F.zeroSectors)
    (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) : A.certVal n d = 0 := by
  obtain ⟨c, -, hc⟩ := List.any_eq_true.1 (List.all_eq_true.1 h S hS)
  let S' : Finset (Fin N) := Finset.univ.filter fun a => S.contains (A.g a : ℕ) = true
  have hc' : jetScaleless N A.F.Lp G (S'.toList.map Fin.val) c = true := by
    rw [hL]
    unfold jetScaleless at hc ⊢
    rw [List.all_eq_true] at hc ⊢
    intro t ht
    have h1 := hc t ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and] at h1 ⊢
    refine ⟨h1.1.imp id ?_, h1.2⟩
    rintro ⟨_, ⟨a, ha, rfl⟩, h2⟩
    exact ⟨a, ⟨a, by simpa [S'] using ha, rfl⟩, h2⟩
  rw [certVal, A.jetVal_eq_zero S' (val_eq_zero_of_jetScaleless A.F G hG hG' S' c hc')
    (fun a ha => ?_) hd, mul_zero]
  simpa [vecGet] using hν (A.g a) (by simpa [S'] using ha)

/-! ### The local hypotheses of a certificate -/

theorem off_of_offOk (A : JetFamily N K) {off : List ℕ}
    (hoff : ∀ b : Fin K, b ∉ Set.range A.g → (b : ℕ) ∈ off) {B o c : ℕ}
    (h : offOk K B o off c = true) : A.Off (decodeVec K B o c) := by
  intro b hb
  rw [decodeVec_eq_toVec_digL]
  exact nonpos_of_intNonpos (List.all_eq_true.1 h b (hoff b hb))

/-- **The local hypotheses of `gcert_reduction_at`** for the values of a jet family: the relations
at the seeds of the certificate, and the vanishing at its zero labels. -/
theorem certVal_local {F : Family} (A : JetFamily N F.nProp) {L : ℕ} {P : ZPoly}
    (h : ∀ i < F.nLoop, jetIbpOk F L P i = true) (hP : A.P = jetPoly F.nProp P)
    (hL : A.F.Lp = L)
    {G : NPoly} (hG : A.F.S.G = G)
    (hG' : ∀ i x, A.F.G' i x = ZPoly.eval (ZPoly.diff i (ZPoly.ofN G)) x)
    (h0 : jetZeroOk F L A.g G = true) {off : List ℕ}
    (hoff : ∀ b : Fin F.nProp, b ∉ Set.range A.g → (b : ℕ) ∈ off) {C : Ctx} {p qe Yb : ℕ}
    {nf : List ℕ} {zs : List (List (ℕ × ℕ))} {bs : List GBlock}
    (hzs : zs = F.zeroSectors.map fun S => S.map fun a => (a, C.B ^ a))
    (hblk : bs.all (GBlock.ok C F.nLoop F.nMom F.nProp p qe Yb nf zs) = true)
    (hs : (seedList bs).all (fun s => offOk F.nProp C.B C.o off s.2.2) = true) {d : ℂ}
    (hd : Irr d) :
    (∀ s ∈ seedList bs,
      F.IBPHoldsAt A.certVal d s.1 s.2.1 (decodeVec F.nProp C.B C.o s.2.2)) ∧
    ∀ l ∈ zeroLabs C p bs, A.certVal (decodeVec F.nProp C.B C.o l) d = 0 := by
  refine ⟨fun s hm => ?_, fun l hl => ?_⟩
  · obtain ⟨hi, hj⟩ := seedList_lt hblk s hm
    exact A.certVal_ibpHoldsAt h hP hL hi hj
      (A.off_of_offOk hoff (List.all_eq_true.1 hs s hm)) hd
  · obtain ⟨S, hS, hν⟩ := zeroLabs_sector hzs hblk l hl
    exact A.certVal_eq_zero hL hG hG' h0 hS hν hd

end JetFamily

end QED.DimReg.F3cJet
