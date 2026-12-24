/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEF3cValFamily

/-!
# The value functions of `f3c` for the relations of `I₆` and `I₇`

`f3cI6` and `f3cI7` are the values of the integrals of the family `f3c` at integer labels that are
nonpositive off the six lines of `I₆`, respectively `I₇`: up to the Minkowski sign `(-1)^|ν|`, the
continued Lee–Pomeransky integrals `JetFamily.jetVal` of `f3cJet6` and `f3cJet7`. Some master
labels are positive off the six lines. There the value is defined as the one at a relabelled
integral over the six lines (`f3cTab6`, `f3cTab7`), the integral of the same function; the masters
are identified with these values through their own Lee–Pomeransky integrals.

* `f3cVal_of_nonneg`: at labels whose representative is nonnegative, the value is that of the
  line family of the six lines.
* `f3cVal_ibpHoldsAt`: the integration-by-parts relations at labels nonpositive off the lines.
* `f3cVal_eq_zero`: the scaleless sectors.
-/

@[expose] public section

open Complex QED.Algebra.IBPCert QED.DimReg QED.DimReg.Sector QED.DimReg.LineCont
open QED.DimReg.F3cJet QED.ThreeLoopE.SetECert QED.DimReg.ThreeLoop
open QED.DimReg.TwoLoopSESector (Irr)

namespace QED.ThreeLoopE

/-- The label that represents `n`: the partner of `n` in the table, or `n` itself. -/
def f3cPartner (T : List (List ℤ × List ℤ)) (n : Fin 9 → ℤ) : Fin 9 → ℤ :=
  ((T.find? fun p => decide (toVec 9 p.1 = n)).map fun p => toVec 9 p.2).getD n

/-- The values of `f3c` from a family over six lines, in the Minkowski sign of the certificates. -/
noncomputable def f3cVal (A : JetFamily 6 9) (T : List (List ℤ × List ℤ))
    (n : Fin 9 → ℤ) (d : ℂ) : ℂ :=
  (-1) ^ (∑ b, n b) * A.jetVal (f3cPartner T n) d

/-- The representative of `I₁₈` on the lines of `I₆`. -/
def f3cTab6 : List (List ℤ × List ℤ) :=
  [([0, 0, 0, 1, 0, 0, 1, 1, 0], [0, 0, 0, 1, 0, 1, 0, 1, 0])]

/-- The representatives of `I₁₄`, `I₁₂`, `I₁₆`, `I₁₈` on the lines of `I₇`. -/
def f3cTab7 : List (List ℤ × List ℤ) :=
  [([1, 1, 0, 0, 0, 1, 0, 1, 0], [1, 0, 1, 0, 1, 0, 1, 0, 0]),
    ([0, 1, 0, 1, 0, 1, 0, 1, 0], [1, 0, 0, 0, 1, 0, 1, 1, 0]),
    ([0, 1, 1, 0, 0, 1, 1, 0, 0], [1, 1, 0, 0, 1, 0, 1, 0, 0]),
    ([0, 0, 0, 1, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 0, 1, 1, 0])]

/-- **The value function of `f3c` for the relation of `I₆`.** -/
noncomputable def f3cI6 : (Fin f3c.nProp → ℤ) → ℂ → ℂ := f3cVal f3cJet6 f3cTab6

/-- **The value function of `f3c` for the relation of `I₇`.** -/
noncomputable def f3cI7 : (Fin f3c.nProp → ℤ) → ℂ → ℂ := f3cVal f3cJet7 f3cTab7

/-- Every label of the table is positive at some position off the six lines. -/
def F3cTabOff (A : JetFamily 6 9) (T : List (List ℤ × List ℤ)) : Prop :=
  ∀ p ∈ T, ∃ b : Fin 9, (∀ i, A.g i ≠ b) ∧ 0 < toVec 9 p.1 b

theorem f3cTab6_off : F3cTabOff f3cJet6 f3cTab6 := by
  change ∀ p ∈ f3cTab6, ∃ b : Fin 9, (∀ i, f3cEmb6 i ≠ b) ∧ 0 < toVec 9 p.1 b
  decide +kernel

theorem f3cTab7_off : F3cTabOff f3cJet7 f3cTab7 := by
  change ∀ p ∈ f3cTab7, ∃ b : Fin 9, (∀ i, f3cEmb7 i ≠ b) ∧ 0 < toVec 9 p.1 b
  decide +kernel

variable {A : JetFamily 6 9} {T : List (List ℤ × List ℤ)}

theorem f3cPartner_of_off (hT : F3cTabOff A T) {n : Fin 9 → ℤ} (hn : A.Off n) :
    f3cPartner T n = n := by
  have h : (T.find? fun p => decide (toVec 9 p.1 = n)) = none := by
    rw [List.find?_eq_none]
    intro p hp he
    obtain ⟨b, hb, h0⟩ := hT p hp
    have he' : toVec 9 p.1 = n := of_decide_eq_true he
    rw [he'] at h0
    exact (hn b fun ⟨i, hi⟩ => hb i hi).not_gt h0
  rw [f3cPartner, h]
  rfl

theorem f3cVal_of_off (hT : F3cTabOff A T) {n : Fin 9 → ℤ} (hn : A.Off n) (d : ℂ) :
    f3cVal A T n d = (-1) ^ (∑ b, n b) * A.jetVal n d := by
  rw [f3cVal, f3cPartner_of_off hT hn]

/-- **The value at a label with nonnegative representative** `m` is, up to the sign, the
continued Lee–Pomeransky integral of the six lines at `m`. -/
theorem f3cVal_of_nonneg {n m : Fin 9 → ℤ} (hm : f3cPartner T n = m) (h0 : ∀ b, 0 ≤ m b) (d : ℂ) :
    (-1) ^ (∑ b, n b) * f3cVal A T n d = A.F.val (m ∘ A.g) d := by
  rw [f3cVal, hm, A.jetVal_of_nonneg h0, ← mul_assoc, ← zpow_add₀ (by norm_num), ← two_mul,
    zpow_mul]
  norm_num

/-! ### The integration-by-parts relations -/

theorem f3cShift (a : Fin 9) (b : ℕ) (n : Fin 9 → ℤ) (i : Fin 9) :
    (n + toVec 9 (Family.shiftVec 9 a b)) i =
      n i + (if i = a then 1 else 0) - (if (i : ℕ) = b then 1 else 0) := by
  simp only [Pi.add_apply, toVec, Family.shiftVec, getD_range_map_int _ i.isLt, Bool.cond_eq_ite,
    Nat.beq_eq, Fin.ext_iff]
  ring

theorem f3cTerm_lab (n : Fin 9 → ℤ) (t : JetTerm 9) :
    n + toVec 9 (f3cTerm t).shift = t.lab n := by
  funext i
  rcases t with _ | ⟨c, a, _ | b⟩
  · simp [f3cTerm, toVec, JetTerm.lab]
  · rw [f3cTerm, f3cShift, ite_eq_right i.isLt.ne]
    simp [JetTerm.lab, Pi.single_apply]
  · rw [f3cTerm, f3cShift]
    simp [JetTerm.lab, Pi.single_apply, Fin.ext_iff]

/-- **The integration-by-parts relations** at labels nonpositive off the six lines. -/
theorem f3cVal_ibpHoldsAt (hT : F3cTabOff A T) (hP : A.P = jetPoly 9 f3cLP) (hL : A.F.Lp = 4)
    {i j : ℕ} (hi : i < 3) (hj : j < 4) {n : Fin 9 → ℤ} (hn : A.Off n) {d : ℂ} (hd : Irr d) :
    f3c.IBPHoldsAt (f3cVal A T) d i j n := by
  have h := A.jetVal_ibp 2 (f3cTerms i j) (by rw [hP, hL]; exact f3cTerms_ibp hi hj) hn hd
  have ht (t : JetTerm 9) : (f3cTerm t).coeff d n * f3cVal A T (t.lab n) d =
      (-1) ^ (∑ b, n b) * (t.coef 2 (fun b => (n b : ℂ)) d * A.jetVal (t.lab n) d) := by
    rcases t with _ | ⟨c, a, _ | b⟩
    · rw [JetTerm.lab, f3cVal_of_off hT hn]
      simp only [f3cTerm, Term.coeff, JetTerm.coef]
      push_cast
      ring
    · have hc : (f3cTerm (some (c, a, none))).coeff d n = (c * n a : ℂ) := by
        simp [f3cTerm, Term.coeff, vecGet]
      rw [hc, JetTerm.coef, JetTerm.lab]
      rcases A.off_add_or hn a with ho | ho
      · have hs : ∑ b, (n + Pi.single a 1 : Fin 9 → ℤ) b = ∑ b, n b + 1 := by
          simp [Finset.sum_add_distrib]
        rw [f3cVal_of_off hT ho, hs, zpow_add_one₀ (by norm_num)]
        ring
      · have h0 := ho 0
        simp only [JetFamily.nuAll, mul_zero, add_zero] at h0
        rw [h0]
        ring
    · have hc : (f3cTerm (some (c, a, some b))).coeff d n = (c * n a : ℂ) := by
        simp [f3cTerm, Term.coeff, vecGet]
      rw [hc, JetTerm.coef, JetTerm.lab]
      rcases A.off_add_or hn a with ho | ho
      · have hs : ∑ b', (n + Pi.single a 1 - Pi.single b 1 : Fin 9 → ℤ) b' = ∑ b, n b := by
          simp [Finset.sum_add_distrib]
        rw [f3cVal_of_off hT (A.off_sub_single ho b), hs]
        ring
      · have h0 := ho 0
        simp only [JetFamily.nuAll, mul_zero, add_zero] at h0
        rw [h0]
        ring
  unfold Family.IBPHoldsAt
  change ((f3c.template i j).map fun t => t.coeff d n * f3cVal A T (n + toVec 9 t.shift) d).sum = 0
  rw [f3cTerms_template i hi j hj, List.map_map]
  refine Eq.trans ?_ (mul_eq_zero_of_right ((-1 : ℂ) ^ (∑ b, n b)) h)
  rw [← list_sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, ← ht t, f3cTerm_lab]

/-! ### Scaleless sectors -/

/-- The check of the scaleless sectors: for each of them a line of the face in which the face
polynomial is homogeneous of degree one. -/
def f3cScalelessOk (g : Fin 6 → Fin 9) (G : NPoly) : Bool :=
  f3c.zeroSectors.all fun S => (List.finRange 6).any fun c =>
    jetScaleless 6 4 G (((List.finRange 6).filter fun a => S.contains (g a : ℕ)).map Fin.val) c

/-- **The scaleless sectors vanish** at labels nonpositive off the six lines. -/
theorem f3cVal_eq_zero (hT : F3cTabOff A T) (hL : A.F.Lp = 4) (G : NPoly) (hG : A.F.S.G = G)
    (hG' : ∀ i x, A.F.G' i x = ZPoly.eval (ZPoly.diff i (ZPoly.ofN G)) x)
    (hS : f3cScalelessOk A.g G = true) {n : Fin 9 → ℤ} (hn : A.Off n) {S : List ℕ}
    (hSm : S ∈ f3c.zeroSectors) (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) :
    f3cVal A T n d = 0 := by
  have h := List.all_eq_true.1 hS S hSm
  obtain ⟨c, -, hc⟩ := List.any_eq_true.1 h
  let S' : Finset (Fin 6) := Finset.univ.filter fun a => S.contains (A.g a : ℕ) = true
  have hc' : jetScaleless 6 A.F.Lp G (S'.toList.map Fin.val) c = true := by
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
  rw [f3cVal_of_off hT hn, A.jetVal_eq_zero S'
    (val_eq_zero_of_jetScaleless A.F G hG hG' S' c hc') (fun a ha => ?_) hd, mul_zero]
  have h2 := hν (A.g a) (by simpa [S'] using ha)
  simpa [vecGet] using h2

/-! ### The two value functions -/

theorem f3cI6_ibpHoldsAt {i j : ℕ} (hi : i < 3) (hj : j < 4) {n : Fin 9 → ℤ}
    (hn : f3cJet6.Off n) {d : ℂ} (hd : Irr d) : f3c.IBPHoldsAt f3cI6 d i j n :=
  f3cVal_ibpHoldsAt f3cTab6_off rfl rfl hi hj hn hd

theorem f3cI7_ibpHoldsAt {i j : ℕ} (hi : i < 3) (hj : j < 4) {n : Fin 9 → ℤ}
    (hn : f3cJet7.Off n) {d : ℂ} (hd : Irr d) : f3c.IBPHoldsAt f3cI7 d i j n :=
  f3cVal_ibpHoldsAt f3cTab7_off rfl rfl hi hj hn hd

theorem f3cI6_eq_zero {n : Fin 9 → ℤ} (hn : f3cJet6.Off n) {S : List ℕ}
    (hSm : S ∈ f3c.zeroSectors) (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) :
    f3cI6 n d = 0 :=
  f3cVal_eq_zero f3cTab6_off rfl i6SixLine.G rfl (fun _ _ => rfl)
    (show f3cScalelessOk f3cEmb6 i6SixLine.G = true by decide +kernel) hn hSm hν hd

theorem f3cI7_eq_zero {n : Fin 9 → ℤ} (hn : f3cJet7.Off n) {S : List ℕ}
    (hSm : S ∈ f3c.zeroSectors) (hν : ∀ a ∈ S, vecGet n a ≤ 0) {d : ℂ} (hd : Irr d) :
    f3cI7 n d = 0 :=
  f3cVal_eq_zero f3cTab7_off rfl i7SixLine.G rfl (fun _ _ => rfl)
    (show f3cScalelessOk f3cEmb7 i7SixLine.G = true by decide +kernel) hn hSm hν hd

end QED.ThreeLoopE
