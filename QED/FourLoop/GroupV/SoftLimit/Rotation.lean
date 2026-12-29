/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.ClosedWord
public import QED.FourLoop.GroupV.SoftLimit.Dual
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Infinitesimal rotations of closed words

`GammaRep.closedWordIntegral_rotation`: at zero external momentum the integral of a closed word with
the lines in dual numbers is the infinitesimal rotation of the integral of the closed word.

* The commutator with `γ₀ γ_j` is a derivation. On a line it gives the line with an insertion of
  `γ_j`, and the variation of the line under a rotation of the photon momenta
  (`rotationCommutator_line`). The sum over the index of a photon is invariant
  (`sum_labelledProduct_rotate`).
* The variation under a rotation of all photon momenta is a sum of derivatives in the coordinate
  directions. Integration by parts moves them to the weights, which depend only on the squares of
  the momenta; so the integral of the variation vanishes
  (`integral_wordDerivative_rotateMomentum`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep ClosedWord

open TrivSqZeroExt (inl inr)

section Algebra

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

omit [NormedAlgebra ℂ 𝔄] in
/-- The second component of a product of matrix-valued dual numbers. -/
private theorem snd_mul_dual (x y : Dual 𝔄) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

/-- The commutator with the generator `γ₀ γ_j` of the rotations in the plane of `0` and `j`. -/
def rotationCommutator (R : GammaRep D 𝔄) (j : Fin D) : 𝔄 →L[ℂ] 𝔄 :=
  (Complex.I / 2) • ((ContinuousLinearMap.mul ℂ 𝔄).flip (R.gamma 0 * R.gamma j) -
    ContinuousLinearMap.mul ℂ 𝔄 (R.gamma 0 * R.gamma j))

/-- The formula for `rotationCommutator`. -/
theorem rotationCommutator_apply (R : GammaRep D 𝔄) (j : Fin D) (x : 𝔄) :
    rotationCommutator R j x = (Complex.I / 2) •
      (x * (R.gamma 0 * R.gamma j) - R.gamma 0 * R.gamma j * x) := rfl

/-- The components of an infinitesimally rotated matrix. -/
theorem infinitesimalRotation_components (R : GammaRep D 𝔄) (j : Fin D) (x : 𝔄) :
    (infinitesimalRotation R j x).fst = x ∧ (infinitesimalRotation R j x).snd =
      rotationCommutator R j x := by
  simp [infinitesimalRotation, rotationCommutator_apply]

/-- The commutator is a derivation. -/
private theorem rotationCommutator_mul (R : GammaRep D 𝔄) (j : Fin D) (x y : 𝔄) :
    rotationCommutator R j (x * y) =
      x * rotationCommutator R j y + rotationCommutator R j x * y := by
  simp only [rotationCommutator_apply, mul_smul_comm, smul_mul_assoc, ← smul_add]
  congr 1
  noncomm_ring

/-- The commutator with the identity vanishes. -/
private theorem rotationCommutator_one (R : GammaRep D 𝔄) (j : Fin D) :
    rotationCommutator R j 1 = 0 := by
  simp [rotationCommutator_apply]

/-- The infinitesimal rotation is a homomorphism into the dual numbers. -/
def rotationHom (R : GammaRep D 𝔄) (j : Fin D) : 𝔄 →ₐ[ℂ] Dual 𝔄 where
  toFun := infinitesimalRotation R j
  map_one' := by
    apply TrivSqZeroExt.ext
    · simp [infinitesimalRotation_components]
    · simp [infinitesimalRotation_components, rotationCommutator_one]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp [infinitesimalRotation_components]
    · simp [infinitesimalRotation_components, rotationCommutator_mul]
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp [infinitesimalRotation_components]
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp [infinitesimalRotation_components]
  commutes' z := by
    have hz : algebraMap ℂ 𝔄 z = z • (1 : 𝔄) := by simp [Algebra.smul_def]
    have hz' : algebraMap ℂ (Dual 𝔄) z = z • (1 : Dual 𝔄) := by
      simpa only [mul_one] using (Algebra.smul_def z (1 : Dual 𝔄)).symm
    rw [hz, hz']
    apply TrivSqZeroExt.ext <;> simp [infinitesimalRotation_components, rotationCommutator_one]

/-- The infinitesimal rotation of the gamma matrices. -/
theorem rotationCommutator_gamma (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0) (k : Fin D) :
    rotationCommutator R j (R.gamma k) =
      if k = 0 then (-Complex.I) • R.gamma j else if k = j then Complex.I • R.gamma 0 else 0 := by
  by_cases h0 : k = 0
  · subst k
    have h₁ : R.gamma 0 * (R.gamma 0 * R.gamma j) = -R.gamma j := by
      rw [← mul_assoc, gamma_mul_self, neg_one_mul]
    have h₂ : R.gamma 0 * R.gamma j * R.gamma 0 = R.gamma j := by
      rw [mul_assoc, gamma_mul_gamma_of_ne R hj, mul_neg, ← mul_assoc,
        gamma_mul_self, neg_one_mul, neg_neg]
    rw [ite_eq_left rfl, rotationCommutator_apply, h₁, h₂, sub_eq_add_neg, ← neg_add, ← two_smul ℂ,
      smul_neg, smul_smul, ← neg_smul]
    congr 1
    ring
  · by_cases hk : k = j
    · subst k
      have h₁ : R.gamma j * (R.gamma 0 * R.gamma j) = R.gamma 0 := by
        rw [← mul_assoc, gamma_mul_gamma_of_ne R hj, neg_mul, mul_assoc,
          gamma_mul_self, mul_neg_one, neg_neg]
      have h₂ : R.gamma 0 * R.gamma j * R.gamma j = -R.gamma 0 := by
        rw [mul_assoc, gamma_mul_self, mul_neg_one]
      rw [ite_eq_right hj, ite_eq_left rfl, rotationCommutator_apply, h₁, h₂, sub_neg_eq_add,
        ← two_smul ℂ, smul_smul]
      congr 1
      ring
    · rw [ite_eq_right h0, ite_eq_right hk, rotationCommutator_apply, ← mul_assoc,
        gamma_mul_gamma_of_ne R h0, neg_mul, mul_assoc,
        gamma_mul_gamma_of_ne R hk, mul_neg, neg_neg, ← mul_assoc, sub_self, smul_zero]

/-- The infinitesimal rotation of a momentum in the plane of `0` and `j`. -/
private def rotateMomentum (j : Fin D) : Momentum D →ₗ[ℂ] Momentum D where
  toFun K := Pi.single 0 (Complex.I * K j) + Pi.single j (-Complex.I * K 0)
  map_add' K L := by
    ext μ
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring
  map_smul' a K := by
    ext μ
    simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The formula for `rotateMomentum`. -/
private theorem rotateMomentum_apply (j : Fin D) (K : Momentum D) :
    rotateMomentum j K = Pi.single 0 (Complex.I * K j) + Pi.single j (-Complex.I * K 0) := rfl

/-- The infinitesimal rotation of `slash K` belongs to the rotated momentum. -/
private theorem rotationCommutator_slash (R : GammaRep D 𝔄) (j : Fin D)
    (hj : j ≠ 0) (K : Momentum D) :
    rotationCommutator R j (R.slash K) = R.slash (rotateMomentum j K) := by
  have hδ : ∀ k : Fin D, K k • rotationCommutator R j (R.gamma k) =
      (if k = 0 then (-Complex.I * K 0) • R.gamma j else 0) +
      (if k = j then (Complex.I * K j) • R.gamma 0 else 0) := by
    intro k
    simp only [rotationCommutator_gamma R j hj]
    split_ifs <;> subst_vars <;> simp_all [smul_smul, mul_comm]
  simp only [GammaRep.slash, map_sum, map_smul, rotateMomentum_apply, Pi.add_apply, add_smul]
  simp_rw [hδ, Pi.single_apply, ite_smul, zero_smul]
  simp [Finset.sum_add_distrib, add_comm]

/-- The infinitesimal rotation of the external momentum. -/
theorem rotationCommutator_external (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0) :
    rotationCommutator R j R.lines.external = R.gamma j := by
  have hi : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
  change rotationCommutator R j (Complex.I • R.gamma 0) = _
  rw [map_smul, rotationCommutator_gamma R j hj, ite_eq_left rfl, smul_smul, hi, one_smul]

/-- The infinitesimal rotation of a line: one term from the external momentum and one from the
momentum of the photons. -/
private theorem rotationCommutator_line (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0)
    (hok : R.lines.IsRegular) (K : Momentum D) (hK : IsInStrip 1 K) :
    rotationCommutator R j (R.lines.line K) + R.lines.line K * R.slash (rotateMomentum j K) *
      R.lines.line K =
      R.lines.line K * R.gamma j * R.lines.line K := by
  let S := R.lines.line K
  let Q := 1 + R.lines.external - R.slash K
  have hSQ : S * Q = -1 := (hok.2.2.1 K hK).1
  have hQS : Q * S = -1 := (hok.2.2.1 K hK).2
  have hQ : rotationCommutator R j Q = R.gamma j - R.slash (rotateMomentum j K) := by
    simp [Q, rotationCommutator_one, rotationCommutator_external R j hj,
      rotationCommutator_slash R j hj]
  have h := congrArg (fun a : 𝔄 => a * S)
    (congrArg (rotationCommutator R j) hSQ)
  change rotationCommutator R j (S * Q) * S = rotationCommutator R j (-1) * S at h
  rw [rotationCommutator_mul, map_neg, rotationCommutator_one, neg_zero, zero_mul, add_mul,
    mul_assoc (rotationCommutator R j S), hQS, mul_neg_one, hQ, mul_sub, sub_mul] at h
  change rotationCommutator R j S + S * R.slash (rotateMomentum j K) * S = S * R.gamma j * S
  apply eq_of_sub_eq_zero
  convert congrArg (fun a : 𝔄 => -a) h using 1 <;> abel

end Algebra

section Word

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- A rotation of both ends of a photon does not change the sum over its index. -/
private theorem sum_rotated_gamma_mul (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0) (B : Dual 𝔄) :
    (∑ k, infinitesimalRotation R j (R.gamma k) * B * infinitesimalRotation R j (R.gamma k)) =
      ∑ k, (inl (R.gamma k) : Dual 𝔄) * B * inl (R.gamma k) := by
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.fst_sum, infinitesimalRotation_components]
  · have h (k : Fin D) :
        R.gamma k * B.fst * rotationCommutator R j (R.gamma k) +
          rotationCommutator R j (R.gamma k) * B.fst * R.gamma k =
          (if k = 0 then
            (-Complex.I) • (R.gamma 0 * B.fst * R.gamma j + R.gamma j * B.fst * R.gamma 0) else 0) +
          (if k = j then
            Complex.I • (R.gamma 0 * B.fst * R.gamma j + R.gamma j * B.fst * R.gamma 0)
              else 0) := by
      by_cases h0 : k = 0
      · subst k
        simp [rotationCommutator_gamma R j hj, Ne.symm hj, smul_add]
      · by_cases hk : k = j
        · subst k
          simp [rotationCommutator_gamma R j hj, hj, smul_add, add_comm]
        · simp [rotationCommutator_gamma R j hj, h0, hk]
    have hsum :
        (∑ k, (R.gamma k * B.fst * rotationCommutator R j (R.gamma k) +
          rotationCommutator R j (R.gamma k) * B.fst * R.gamma k)) = 0 := by
      simp_rw [h]
      simp [Finset.sum_add_distrib, neg_smul]
      abel
    simp only [TrivSqZeroExt.snd_sum, snd_mul_dual, infinitesimalRotation_components,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      mul_zero, zero_mul, zero_add, add_zero, add_mul]
    have hassoc (k : Fin D) :
        R.gamma k * B.fst * rotationCommutator R j (R.gamma k) +
          (R.gamma k * B.snd * R.gamma k + rotationCommutator R j (R.gamma k) * B.fst * R.gamma k) =
        R.gamma k * B.snd * R.gamma k + (R.gamma k * B.fst * rotationCommutator R j (R.gamma k) +
          rotationCommutator R j (R.gamma k) * B.fst * R.gamma k) := by abel
    simp_rw [hassoc]
    rw [Finset.sum_add_distrib, hsum, add_zero]

/-- A list is cut at its first element with a property. -/
private theorem exists_split_first {α : Type} (p : α → Bool) (l : List α)
    (h : 0 < l.countP p) :
    ∃ a b c, l = a ++ b :: c ∧ p b = true ∧ a.countP p = 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : p b = true
    · exact ⟨[], b, l, rfl, hb, rfl⟩
    · obtain ⟨a, x, c, hl, hx, ha⟩ := ih (by simpa [List.countP_cons, hb] using h)
      exact ⟨b :: a, x, c, by simp [hl], hx, by simp [hb, ha]⟩

/-- A list with exactly two elements with a property is cut at these two. -/
private theorem exists_split_pair {α : Type} (p : α → Bool) (l : List α)
    (h : l.countP p = 2) :
    ∃ a x b z c, l = a ++ x :: (b ++ z :: c) ∧ p x = true ∧ p z = true ∧
      a.countP p = 0 ∧ b.countP p = 0 ∧ c.countP p = 0 := by
  obtain ⟨a, x, l', hl, hx, ha⟩ := exists_split_first p l (by omega)
  have h' : l'.countP p = 1 := by
    rw [hl, List.countP_append, List.countP_cons, ite_eq_left hx, ha] at h
    omega
  obtain ⟨b, z, c, hl', hz, hb⟩ := exists_split_first p l' (by omega)
  have hc : c.countP p = 0 := by
    rw [hl', List.countP_append, List.countP_cons, ite_eq_left hz, hb] at h'
    omega
  exact ⟨a, x, b, z, c, hl.trans (by rw [hl']), hx, hz, ha, hb, hc⟩

/-- The matrices of one photon with two ends may be rotated without a change of the sum over the
indices. -/
private theorem sum_labelledProduct_rotate_one {α ι : Type} [Fintype ι] [DecidableEq ι]
    (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0) (l : List α) (c : α → Dual 𝔄)
    (tag : α → Option ι) (i : ι) (hc : l.countP (fun a => decide (tag a = some i)) = 2)
    (g g' : ι → Fin D → Dual 𝔄) (hg : g i = fun k => infinitesimalRotation R j (R.gamma k))
    (hg' : g' i = fun k => inl (R.gamma k)) (heq : ∀ a ≠ i, g a = g' a) :
    (∑ r, labelledProduct l c tag g r) = ∑ r, labelledProduct l c tag g' r := by
  let eqv := Equiv.funSplitAt i (Fin D)
  obtain ⟨a, x, b, z, c', hl, hx, hz, ha, hb, hc'⟩ := exists_split_pair _ l hc
  have hx' : tag x = some i := of_decide_eq_true hx
  have hz' : tag z = some i := of_decide_eq_true hz
  have sum_split (f : (ι → Fin D) → Dual 𝔄) :
      (∑ r, f r) = ∑ b₀ : {x // x ≠ i} → Fin D, ∑ k : Fin D, f (eqv.symm (k,b₀)) := by
    calc
      (∑ r, f r) = ∑ q : Fin D × ({x // x ≠ i} → Fin D), f (eqv.symm q) :=
        Fintype.sum_equiv eqv _ _ (by simp)
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [sum_split, sum_split]
  apply Finset.sum_congr rfl
  intro r₀ _
  let r₁ := eqv.symm (0,r₀)
  have hs (m : List α) (hm : m.countP (fun a => decide (tag a = some i)) = 0)
      (g₁ : ι → Fin D → Dual 𝔄) (hg₁ : ∀ a ≠ i, g₁ a = g a) (k : Fin D) :
      labelledProduct m c tag g₁ (eqv.symm (k,r₀)) = labelledProduct m c tag g r₁ := by
    unfold labelledProduct
    congr 1
    apply List.map_congr_left
    intro q hq
    have hn : tag q ≠ some i := by simpa using (List.countP_eq_zero.mp hm) q hq
    cases ht : tag q with
    | none => simp
    | some a₀ =>
      have hne : a₀ ≠ i := by intro he; exact hn (ht.trans (congrArg some he))
      simp [hg₁ _ hne, r₁, eqv, Equiv.funSplitAt, Equiv.piSplitAt, hne]
  have hfactor (g₁ : ι → Fin D → Dual 𝔄) (hg₁ : ∀ a ≠ i, g₁ a = g a) (k : Fin D) :
      labelledProduct l c tag g₁ (eqv.symm (k,r₀)) =
        (labelledProduct a c tag g r₁ * c x) * (g₁ i k *
          (labelledProduct b c tag g r₁ * c z) * g₁ i k) * labelledProduct c' c tag g r₁ := by
    have h_at : eqv.symm (k,r₀) i = k := by simp [eqv, Equiv.funSplitAt, Equiv.piSplitAt]
    rw [hl]
    simp only [labelledProduct, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      hx', hz', Option.elim_some, h_at]
    change labelledProduct a c tag g₁ (eqv.symm (k,r₀)) * (c x * g₁ i k *
      (labelledProduct b c tag g₁ (eqv.symm (k,r₀)) * (c z * g₁ i k *
        labelledProduct c' c tag g₁ (eqv.symm (k,r₀))))) = _
    rw [hs a ha g₁ hg₁, hs b hb g₁ hg₁, hs c' hc' g₁ hg₁]
    simp only [labelledProduct, mul_assoc]
  simp_rw [hfactor g (fun _ _ => rfl), hfactor g' (fun a h => (heq a h).symm), hg, hg']
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_rotated_gamma_mul R j hj]

/-- The matrices of all photons may be rotated without a change of the sum over the indices. -/
private theorem sum_labelledProduct_rotate {α ι : Type} [Fintype ι] [DecidableEq ι]
    (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0) (l : List α) (c : α → Dual 𝔄)
    (tag : α → Option ι) (hc : ∀ i, l.countP (fun a => decide (tag a = some i)) = 2) :
    (∑ r, labelledProduct l c tag (fun _ k => infinitesimalRotation R j (R.gamma k)) r) =
      ∑ r, labelledProduct l c tag (fun _ k => inl (R.gamma k)) r := by
  let g (s : Finset ι) (i : ι) (k : Fin D) : Dual 𝔄 :=
    if i ∈ s then infinitesimalRotation R j (R.gamma k) else inl (R.gamma k)
  have h (s : Finset ι) :
      (∑ r, labelledProduct l c tag (g s) r) = ∑ r, labelledProduct l c tag (g ∅) r := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [← ih]
      apply sum_labelledProduct_rotate_one R j hj l c tag i (hc i) (g (insert i s)) (g s)
      · funext k
        simp [g]
      · funext k
        simp [g, hi]
      · intro a ha
        funext k
        simp [g, ha]
  simpa [g] using h Finset.univ

end Word

section Momentum

variable {D : ℕ} [NeZero D] {U : Finset Photon}

/-- A rotation of all photon momenta rotates their sum. -/
private theorem momentumSum_rotateMomentum (u : Times) (s : Finset U) (j : Fin D)
    (z : ComplexMomenta U D) :
    momentumSum u s (fun i => rotateMomentum j (z i)) = rotateMomentum j (momentumSum u s z) := by
  simp [momentumSum_apply]

end Momentum

section Evaluation

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- Each photon of a closed word has two ends. -/
private theorem countP_photonLabel {U : Finset Photon} {v : List (Point 4)}
    (hv : IsClosedWord U v) (i : U) :
    (pointOrder v).countP (fun k => decide ((photonLabel U ∘ v.get) k = some i)) = 2 := by
  have h (p : Point 4) : decide (photonLabel U p = some i) =
    (p == Point.photon (i : Photon)) := by
    cases p with
    | photon l =>
      by_cases hl : l ∈ U
      · change decide (photonLabel U (.photon l) = some i) =
          decide (Point.photon l = Point.photon (i : Photon))
        simp [photonLabel, hl, Subtype.ext_iff]
      · have hli : l ≠ (i : Photon) := fun he => hl (he.symm ▸ i.property)
        simp [photonLabel, hl, hli]
    | external => simp [photonLabel]
    | unit => simp [photonLabel]
    | transfer => simp [photonLabel]
  simp only [pointOrder, List.countP_reverse, Function.comp_apply]
  simp_rw [h]
  have he : (List.ofFn (id : Fin v.length → Fin v.length)).map v.get = v := by
    rw [List.map_ofFn, Function.comp_id, List.ofFn_get]
  change List.countP ((fun p : Point 4 => p == Point.photon (i : Photon)) ∘ v.get)
    (List.ofFn id) = 2
  rw [← List.countP_map, he, ← List.count_eq_countP, hv.1, ite_eq_left i.property]

omit [NeZero D] in
/-- A homomorphism of rings may be applied to the lines and to the matrices at the points. -/
private theorem map_contractedWord {B C : Type} [Semiring B] [Semiring C] (F : B →+* C)
    (U : Finset Photon) (v : List (Point 4)) (L : ℕ → B) (W : B) (g : U → Fin D → B) :
    F (contractedWord U v L W g) =
      contractedWord U v (fun e => F (L e)) (F W) (fun i k => F (g i k)) := by
  unfold contractedWord
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold labelledProduct
  rw [← List.prod_map_hom]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, lineMulPoint, map_mul, apply_ite, map_one]
  cases h : v.get k with
  | photon i => by_cases hi : i ∈ U <;> simp [photonLabel, pointFactor, hi]
  | external => simp [photonLabel, pointFactor]
  | unit => simp [photonLabel, pointFactor]
  | transfer => simp [photonLabel, pointFactor]

/-- The first components of `x`, `y` and `z` agree, and the second component of `z` is the
combination of those of `x` and `y` with the coefficients `a` and `b`. -/
private def IsAffineCombination (a b : ℂ) (x y z : Dual 𝔄) : Prop :=
  x.fst = z.fst ∧ y.fst = z.fst ∧ a • x.snd + b • y.snd = z.snd

/-- The relation holds for a matrix without second component. -/
private theorem isAffineCombination_inl (a b : ℂ) (x : 𝔄) :
    IsAffineCombination a b (inl x) (inl x) (inl x) := by
  simp [IsAffineCombination]

/-- The relation holds for the identity. -/
private theorem isAffineCombination_one (a b : ℂ) :
    IsAffineCombination a b (1 : Dual 𝔄) 1 1 := by
  simp [IsAffineCombination]

/-- The relation is kept by products. -/
private theorem IsAffineCombination.mul {a b : ℂ} {x y z x' y' z' : Dual 𝔄}
    (h : IsAffineCombination a b x y z) (h' : IsAffineCombination a b x' y' z') :
    IsAffineCombination a b (x * x') (y * y') (z * z') := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨hx', hy', hz'⟩ := h'
  refine ⟨by simp [hx, hx'], by simp [hy, hy'], ?_⟩
  simp only [snd_mul_dual, hx, hy, hx', hy', ← hz, ← hz',
    mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm]
  abel

/-- The relation is kept by finite sums. -/
private theorem IsAffineCombination.sum {ι : Type} (s : Finset ι) {a b : ℂ} {x y z : ι → Dual 𝔄}
    (h : ∀ i ∈ s, IsAffineCombination a b (x i) (y i) (z i)) :
    IsAffineCombination a b (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  unfold IsAffineCombination at *
  simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  exact ⟨Finset.sum_congr rfl fun i hi => (h i hi).1,
    Finset.sum_congr rfl fun i hi => (h i hi).2.1,
    Finset.sum_congr rfl fun i hi => (h i hi).2.2⟩

omit [NeZero D] in
/-- The relation for the lines and the external vertex gives the relation for a closed word. -/
private theorem isAffineCombination_contractedWord {a b : ℂ} (U : Finset Photon)
    (v : List (Point 4))
    {L₁ L₂ L₃ : ℕ → Dual 𝔄} {W₁ W₂ W₃ : Dual 𝔄} {g : U → Fin D → 𝔄}
    (hL : ∀ e < lineCount v, IsAffineCombination a b (L₁ e) (L₂ e) (L₃ e))
    (hW : IsAffineCombination a b W₁ W₂ W₃) :
    IsAffineCombination a b
      (contractedWord U v L₁ W₁ (fun i k => inl (g i k)))
      (contractedWord U v L₂ W₂ (fun i k => inl (g i k)))
      (contractedWord U v L₃ W₃ (fun i k => inl (g i k))) := by
  unfold contractedWord
  apply IsAffineCombination.sum
  intro r _
  unfold labelledProduct
  have hf (k : Fin v.length) :
      IsAffineCombination a b (lineMulPoint U v L₁ W₁ k)
        (lineMulPoint U v L₂ W₂ k) (lineMulPoint U v L₃ W₃ k) := by
    unfold lineMulPoint
    apply IsAffineCombination.mul
    · by_cases hk : k.val < lineCount v
      · simpa [hk] using hL k.val hk
      · simpa [hk] using isAffineCombination_one (𝔄 := 𝔄) a b
    · cases v.get k with
      | photon i =>
        by_cases hi : i ∈ U
        · simpa [pointFactor, hi] using isAffineCombination_one (𝔄 := 𝔄) a b
        · simp [pointFactor, hi, IsAffineCombination]
      | external => exact hW
      | unit | transfer => exact isAffineCombination_one a b
  generalize pointOrder v = l
  induction l with
  | nil => exact isAffineCombination_one a b
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons]
    apply IsAffineCombination.mul _ ih
    refine IsAffineCombination.mul (hf k) ?_
    cases (photonLabel U ∘ v.get) k with
    | none => exact isAffineCombination_one a b
    | some i => exact isAffineCombination_inl a b (g i (r i))

/-- The dual number with given components. -/
private def dualPair (x dx : 𝔄) : Dual 𝔄 := inl x + inr dx

/-- The first component of a dual number as a continuous linear map. -/
private def fstCLM : Dual 𝔄 →L[ℂ] 𝔄 :=
  (TrivSqZeroExt.fstHom ℂ 𝔄 𝔄).toLinearMap.mkContinuous 1 fun x => by
    change ‖x.fst‖ ≤ 1 * ‖x‖
    simp [TrivSqZeroExt.norm_def]

/-- The second component of a dual number as a continuous linear map. -/
private def sndCLM : Dual 𝔄 →L[ℂ] 𝔄 :=
  (show Dual 𝔄 →ₗ[ℂ] 𝔄 from
    { toFun := TrivSqZeroExt.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 fun x => by
    change ‖x.snd‖ ≤ 1 * ‖x‖
    simp [TrivSqZeroExt.norm_def]

/-- The dual number with a given second component, as a continuous linear map. -/
private def inrCLM : 𝔄 →L[ℂ] Dual 𝔄 :=
  (show 𝔄 →ₗ[ℂ] Dual 𝔄 from
    { toFun := inr
      map_add' := TrivSqZeroExt.inr_add 𝔄
      map_smul' := TrivSqZeroExt.inr_smul 𝔄 }).mkContinuous 1 fun x => by
    change ‖(inr x : Dual 𝔄)‖ ≤ 1 * ‖x‖
    rw [TrivSqZeroExt.norm_inr, one_mul]

/-- The dual number with a given first component, as a continuous linear map. -/
private def inlCLM : 𝔄 →L[ℂ] Dual 𝔄 :=
  (TrivSqZeroExt.inlAlgHom ℂ 𝔄 𝔄).toLinearMap.mkContinuous 1 fun x => by
    change ‖(inl x : Dual 𝔄)‖ ≤ 1 * ‖x‖
    simp

/-- `GammaRep.slash` as a continuous linear map. -/
private def slashCLM (R : GammaRep D 𝔄) : Momentum D →L[ℂ] 𝔄 :=
  ∑ μ : Fin D, (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj μ) (R.gamma μ))

omit [NeZero D] in
/-- `slashCLM` is `GammaRep.slash`. -/
private theorem slashCLM_apply (R : GammaRep D 𝔄) (K : Momentum D) :
    slashCLM R K = R.slash K := by
  simp [slashCLM, GammaRep.slash]

end Evaluation

section Derivative

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] {U : Finset Photon}

/-- The unit vector for the component `μ` of the momentum of the photon `i`. -/
private def coordinate (i : U) (μ : Fin D) : RealMomenta U D :=
  Pi.single i (Pi.single μ (1 : ℝ))

/-- The complex unit vector for the component `μ` of the momentum of the photon `i`. -/
private def complexCoordinate (i : U) (μ : Fin D) : ComplexMomenta U D :=
  Pi.single i (Pi.single μ (1 : ℂ))

/-- The momenta along a coordinate direction. -/
private theorem unitMomenta_add_smul (y : RealMomenta U D) (i : U) (μ : Fin D) (s : ℝ) :
    unitMomenta (y + s • coordinate i μ) = unitMomenta y + s • complexCoordinate i μ := by
  ext l ν
  by_cases hl : l = i <;> by_cases hν : ν = μ <;>
    simp [unitMomenta, scaledMomentum, coordinate, complexCoordinate, hl, hν,
      Complex.real_smul, add_right_comm]

/-- The derivative of a line when its momentum moves along a direction `d`. -/
private theorem hasDerivAt_line (R : GammaRep D 𝔄) (h₂ : R.lines.IsRegular)
    (p : ℝ → Momentum D) (hp : Continuous p) (hs : ∀ s, IsInStrip 1 (p s)) (d : Momentum D)
    (ha : ∀ s : ℝ, p s - p 0 = s • d) :
    HasDerivAt (fun s => R.lines.line (p s))
    (-(R.lines.line (p 0) * R.slash d * R.lines.line (p 0))) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let b (s : ℝ) := -(R.lines.line (p 0) * R.slash d * R.lines.line (p s))
  have hc : Continuous b :=
    (continuous_const.mul ((line_bounds _ h₂).1.comp_continuous hp hs)).neg
  refine (hc.continuousAt.continuousWithinAt.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs₀
  have hn : s ≠ 0 := hs₀
  have hres := (line_bounds _ h₂).2.1 (p 0) (p s) (hs 0) (hs s)
  change R.lines.line (p 0) - R.lines.line (p s) =
    R.lines.line (p 0) * R.slash (p s - p 0) * R.lines.line (p s) at hres
  rw [ha, ← slashCLM_apply, LinearMapClass.map_smul_of_tower, slashCLM_apply,
    mul_smul_comm, smul_mul_assoc] at hres
  rw [zero_add, ← neg_sub, hres, ← smul_neg, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- The dual number `J` is the value and the derivative of `f` at zero. -/
private def HasDualDeriv (f : ℝ → 𝔄) (J : Dual 𝔄) : Prop :=
  f 0 = J.fst ∧ HasDerivAt f J.snd 0

/-- The value and the derivative of a constant function. -/
private theorem hasDualDeriv_const (x : 𝔄) :
    HasDualDeriv (fun _ => x) (inl x) :=
  ⟨rfl, hasDerivAt_const 0 x⟩

/-- The product rule in dual numbers. -/
private theorem HasDualDeriv.mul {f g : ℝ → 𝔄} {J K : Dual 𝔄}
    (hf : HasDualDeriv f J) (hg : HasDualDeriv g K) :
    HasDualDeriv (fun s => f s * g s) (J * K) := by
  refine ⟨by simp only [TrivSqZeroExt.fst_mul, hf.1, hg.1], ?_⟩
  simpa only [hf.1, hg.1, snd_mul_dual, add_comm] using hf.2.fun_mul hg.2

omit [NeZero D] in
/-- The value and the derivative of a closed word, from those of its lines. -/
private theorem hasDualDeriv_contractedWord (U : Finset Photon) (v : List (Point 4))
    (L : ℕ → ℝ → 𝔄) (L' : ℕ → Dual 𝔄) (W : 𝔄) (g : U → Fin D → 𝔄)
    (hL : ∀ e < lineCount v, HasDualDeriv (L e) (L' e)) :
    HasDualDeriv (fun s => contractedWord U v (fun e => L e s) W g)
      (contractedWord U v L' (inl W) (fun i k => inl (g i k))) := by
  have hv (p : Point 4) :
      HasDualDeriv (fun _ => pointFactor U W p) (pointFactor U (inl W) p) := by
    cases p with
    | photon i =>
      by_cases hi : i ∈ U
      · simpa [pointFactor, hi] using hasDualDeriv_const (1 : 𝔄)
      · simpa [pointFactor, hi] using hasDualDeriv_const (0 : 𝔄)
    | external => exact hasDualDeriv_const W
    | unit | transfer => simpa [pointFactor] using hasDualDeriv_const (1 : 𝔄)
  have hf (k : Fin v.length) :
      HasDualDeriv (fun s => lineMulPoint U v (fun e => L e s) W k)
        (lineMulPoint U v L' (inl W) k) := by
    unfold lineMulPoint
    refine HasDualDeriv.mul ?_ (hv (v.get k))
    by_cases hk : k.val < lineCount v
    · simpa only [hk, ite_true] using hL k.val hk
    · simpa [hk] using hasDualDeriv_const (1 : 𝔄)
  have hword (r : U → Fin D) (l : List (Fin v.length)) :
      HasDualDeriv (fun s => labelledProduct l (lineMulPoint U v (fun e => L e s) W)
          (photonLabel U ∘ v.get) g r)
        (labelledProduct l (lineMulPoint U v L' (inl W)) (photonLabel U ∘ v.get)
          (fun i k => inl (g i k)) r) := by
    induction l with
    | nil => simpa [labelledProduct] using hasDualDeriv_const (1 : 𝔄)
    | cons k l ih =>
      simp only [labelledProduct, List.map_cons, List.prod_cons]
      refine HasDualDeriv.mul (HasDualDeriv.mul (hf k) ?_) ih
      cases (photonLabel U ∘ v.get) k with
      | none => simpa using hasDualDeriv_const (1 : 𝔄)
      | some i => exact hasDualDeriv_const (g i (r i))
  unfold HasDualDeriv contractedWord
  rw [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
  exact ⟨Finset.sum_congr rfl (fun r _ => (hword r _).1),
    HasDerivAt.fun_sum (fun r _ => (hword r _).2)⟩

/-- The matrix of a closed word at zero external momentum. -/
private def restWord (R : GammaRep D 𝔄) (u : Times) (v : List (Point 4))
    (W : 𝔄) (y : RealMomenta U D) : 𝔄 :=
  contractedWord U v (fun e => R.lines.line (gapSum u v e y)) W (fun _ => R.gamma)

/-- A line and its variation when its momentum changes by `dK`. -/
private def lineVariation (R : GammaRep D 𝔄) (K dK : Momentum D) : Dual 𝔄 :=
  dualPair (R.lines.line K) (-(R.lines.line K * R.slash dK * R.lines.line K))

/-- A closed word and its variation when the photon momenta change by `d`. -/
private def wordVariation (R : GammaRep D 𝔄) (u : Times) (v : List (Point 4)) (W : 𝔄)
    (y : RealMomenta U D) (d : ComplexMomenta U D) : Dual 𝔄 :=
  contractedWord U v (fun e =>
    lineVariation R (gapSum u v e y) (momentumSum u (openPhotons U (photonsOver v e)) d))
    (inl W) (fun _ k => inl (R.gamma k))

/-- The variation of a line as a linear map of the change of its momentum. -/
private def lineDerivative (R : GammaRep D 𝔄) (K : Momentum D) : Momentum D →ₗ[ℂ] 𝔄 :=
  -((LinearMap.mulRight ℂ (R.lines.line K)).comp
    ((LinearMap.mulLeft ℂ (R.lines.line K)).comp (slashCLM R).toLinearMap))

/-- `lineDerivative` is the second component of `lineVariation`. -/
private theorem lineDerivative_apply (R : GammaRep D 𝔄) (K d : Momentum D) :
    lineDerivative R K d = (lineVariation R K d).snd := by
  simp [lineDerivative, lineVariation, dualPair, slashCLM_apply]

/-- The variation of a closed word is linear in the change of the momenta. -/
private theorem isAffineCombination_wordVariation (R : GammaRep D 𝔄) (u : Times)
    (v : List (Point 4)) (W : 𝔄)
    (y : RealMomenta U D) (a b : ℂ) (d d' : ComplexMomenta U D) :
    IsAffineCombination a b (wordVariation R u v W y d) (wordVariation R u v W y d')
      (wordVariation R u v W y (a • d + b • d')) := by
  unfold wordVariation
  refine isAffineCombination_contractedWord U v ?_ (isAffineCombination_inl a b W)
  intro e _
  refine ⟨rfl, rfl, ?_⟩
  simp only [← lineDerivative_apply, map_add, map_smul]

/-- The derivative of a closed word with respect to the photon momenta, as a complex linear map. -/
private def wordDerivative (R : GammaRep D 𝔄) (u : Times) (v : List (Point 4))
    (W : 𝔄) (y : RealMomenta U D) :
    ComplexMomenta U D →ₗ[ℂ] 𝔄 where
  toFun d := (wordVariation R u v W y d).snd
  map_add' d d' := by
    simpa only [one_smul] using (isAffineCombination_wordVariation R u v W y 1 1 d d').2.2.symm
  map_smul' a d := by
    simpa only [zero_smul, add_zero, RingHom.id_apply] using
      (isAffineCombination_wordVariation R u v W y a 0 d d).2.2.symm

/-- The derivative of a closed word in a real coordinate direction. -/
private theorem hasLineDerivAt_restWord (R : GammaRep D 𝔄) (h₂ : R.lines.IsRegular)
    (u : Times) (hu : ∀ i : Photon, 0 < u i ∧ u i ≤ 1) (v : List (Point 4)) (hv : IsClosedWord U v)
    (W : 𝔄) (y : RealMomenta U D) (i : U) (μ : Fin D) :
    HasLineDerivAt ℝ (restWord R u v W) (wordDerivative R u v W y (complexCoordinate i μ))
      y (coordinate i μ) := by
  let step (s : ℝ) : RealMomenta U D := y + s • coordinate i μ
  have hc : Continuous step := continuous_const.add (continuous_id.smul continuous_const)
  let L (e : ℕ) (s : ℝ) := gapSum u v e (step s)
  let L' (e : ℕ) := lineVariation R (gapSum u v e y)
    (momentumSum u (openPhotons U (photonsOver v e)) (complexCoordinate i μ))
  have hL (e : ℕ) (he : e < lineCount v) :
      HasDualDeriv (fun s => R.lines.line (L e s)) (L' e) := by
    have hbase : L e 0 = gapSum u v e y := by simp [L, step]
    refine ⟨by simp [L', lineVariation, dualPair, hbase], ?_⟩
    have hcont : Continuous (L e) := (continuous_momentumSum (D := D) u _).comp hc
    have hs (s : ℝ) : IsInStrip 1 (L e s) := isInStrip_momentumSum u hu
      (openPhotons_nonempty hv he) (step s)
    have ha (s : ℝ) : L e s - L e 0 =
        s • momentumSum u (openPhotons U (photonsOver v e)) (complexCoordinate i μ) := by
      simp [L, step, gapSum, unitMomenta_add_smul, LinearMap.map_smul_of_tower, add_sub_cancel_left]
    simpa [L', lineVariation, dualPair, hbase] using hasDerivAt_line R h₂ (L e) hcont hs _ ha
  exact (hasDualDeriv_contractedWord U v (fun e s => R.lines.line (L e s))
    L' W (fun _ => R.gamma) hL).2

end Derivative

section Growth

variable {D : ℕ} [NeZero D] {U : Finset Photon}

variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The matrix of a closed word has polynomial growth. -/
private theorem hasPolynomialGrowth_restWord (R : GammaRep D 𝔄) (h₂ : R.lines.IsRegular)
    (u : Times) (hu : ∀ i : Photon, 0 < u i ∧ u i ≤ 1) (v : List (Point 4))
    (hv : IsClosedWord U v) (W : 𝔄) :
    HasPolynomialGrowth (restWord (U := U) R u v W) :=
  hasPolynomialGrowth_contractedWord v _ W _ fun _ he =>
    hasPolynomialGrowth_line R.lines h₂ u hu (openPhotons_nonempty hv he)

/-- The derivative of a closed word has polynomial growth. -/
private theorem hasPolynomialGrowth_wordDerivative (R : GammaRep D 𝔄) (h₂ : R.lines.IsRegular)
    (u : Times) (hu : ∀ i : Photon, 0 < u i ∧ u i ≤ 1) (v : List (Point 4)) (hv : IsClosedWord U v)
    (W : 𝔄) (d : ComplexMomenta U D) :
    HasPolynomialGrowth (fun y => wordDerivative R u v W y d) := by
  change HasPolynomialGrowth (fun y => sndCLM (wordVariation R u v W y d))
  apply HasPolynomialGrowth.clm
  apply hasPolynomialGrowth_contractedWord
  intro e he
  have h := hasPolynomialGrowth_line R.lines h₂ u hu (openPhotons_nonempty hv he)
  change HasPolynomialGrowth (fun y =>
    inlCLM (R.lines.line (gapSum u v e y)) +
    inrCLM (-(R.lines.line (gapSum u v e y) *
      R.slash (momentumSum u (openPhotons U (photonsOver v e)) d) * R.lines.line (gapSum u v e y))))
  exact HasPolynomialGrowth.add (HasPolynomialGrowth.clm inlCLM h)
    (HasPolynomialGrowth.clm inrCLM (HasPolynomialGrowth.neg
      (HasPolynomialGrowth.mul (HasPolynomialGrowth.mul h (hasPolynomialGrowth_const _)) h)))

/-- The matrix of a closed word with the lines in dual numbers. -/
private def dualWord (R : GammaRep D 𝔄) (j : Fin D) (u : Times) (v : List (Point 4))
    (W : 𝔄) (y : RealMomenta U D) : Dual 𝔄 :=
  contractedWord U v (fun e => (R.dualLines j).line (gapSum u v e y)) (infinitesimalRotation R j W)
    (fun _ => (R.dualLines j).gamma)

/-- A closed word with the lines in dual numbers has polynomial growth. -/
private theorem hasPolynomialGrowth_dualWord (R : GammaRep D 𝔄) (j : Fin D) (h₂ : R.lines.IsRegular)
    (u : Times) (hu : ∀ i : Photon, 0 < u i ∧ u i ≤ 1) (v : List (Point 4))
    (hv : IsClosedWord U v) (W : 𝔄) :
    HasPolynomialGrowth (dualWord (U := U) R j u v W) := by
  apply hasPolynomialGrowth_contractedWord
  intro e he
  have h := hasPolynomialGrowth_line R.lines h₂ u hu (openPhotons_nonempty hv he)
  change HasPolynomialGrowth (fun y => inlCLM (R.lines.line (gapSum u v e y)) +
    inrCLM (R.lines.line (gapSum u v e y) * R.gamma j * R.lines.line (gapSum u v e y)))
  exact HasPolynomialGrowth.add (HasPolynomialGrowth.clm inlCLM h)
    (HasPolynomialGrowth.clm inrCLM
      (HasPolynomialGrowth.mul (HasPolynomialGrowth.mul h (hasPolynomialGrowth_const _)) h))

end Growth

section WeightDerivative

variable {D : ℕ} [NeZero D] {U : Finset Photon}

/-- The derivatives of the components of the momenta. -/
private theorem hasLineDerivAt_unitMomenta (y : RealMomenta U D) (i l : U) (μ ν : Fin D) :
    HasLineDerivAt ℝ (fun y' => unitMomenta y' l ν) (complexCoordinate i μ l ν) y
      (coordinate i μ) := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 0 := by
    change HasDerivAt (fun s : ℝ => Complex.ofRealCLM s) (Complex.ofRealCLM 1) 0
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have h' := (h.mul_const (complexCoordinate i μ l ν)).const_add (unitMomenta y l ν)
  change HasDerivAt (fun s : ℝ => unitMomenta (y + s • coordinate i μ) l ν) _ _
  simp_rw [unitMomenta_add_smul, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  simpa only [one_mul] using h'

/-- The logarithmic derivative of the weights in a coordinate direction. -/
private def logDerivative (t : Times) (y : RealMomenta U D) (i : U) (μ : Fin D) : ℂ :=
  -2 * (t i : ℂ) * unitMomenta y i μ

/-- The derivatives of the squares of the momenta. -/
private theorem hasLineDerivAt_sqNorm (y : RealMomenta U D) (i l : U) (μ : Fin D) :
    HasLineDerivAt ℝ (fun y' => GammaRep.sqNorm (unitMomenta y' l))
      (if l = i then 2 * unitMomenta y l μ else 0) y (coordinate i μ) := by
  have h (ν : Fin D) :
      HasDerivAt (fun s : ℝ => unitMomenta (y + s • coordinate i μ) l ν ^ 2)
        (2 * unitMomenta y l ν * complexCoordinate i μ l ν) 0 := by
    have hz := hasLineDerivAt_unitMomenta y i l μ ν
    change HasDerivAt (fun s : ℝ => unitMomenta (y + s • coordinate i μ) l ν) _ _ at hz
    simpa using hz.fun_pow 2
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun ν _ => h ν)
  change HasDerivAt (fun s : ℝ => ∑ ν : Fin D, unitMomenta (y + s • coordinate i μ) l ν ^ 2) _ _
  convert hsum using 1
  by_cases hli : l = i
  · subst l
    simp [complexCoordinate, Pi.single_apply, mul_ite]
  · simp [complexCoordinate, hli]

/-- The derivatives of the weight of one photon. -/
private theorem hasLineDerivAt_photonDensity (t u : Times) (y : RealMomenta U D)
    (i l : U) (μ : Fin D) :
    HasLineDerivAt ℝ (fun y' => photonDensity ⟨u l, t l⟩ (y' l))
      (if l = i then logDerivative t y i μ * photonDensity ⟨u l, t l⟩ (y l) else 0)
      y (coordinate i μ) := by
  let c : ℂ := ((u l ^ 2 * (t l / Real.pi ^ ((D : ℝ) / 2)) : ℝ) : ℂ)
  have h := hasLineDerivAt_sqNorm y i l μ
  change HasDerivAt (fun s : ℝ => GammaRep.sqNorm (unitMomenta (y + s • coordinate i μ) l)) _ _ at h
  have h' := ((h.const_mul (-(t l : ℂ))).cexp).const_mul c
  change HasDerivAt (fun s : ℝ => c * Complex.exp (-(t l : ℂ) *
    GammaRep.sqNorm (unitMomenta (y + s • coordinate i μ) l))) _ _
  convert h' using 1
  simp only [zero_smul, add_zero]
  by_cases hli : l = i
  · subst l
    simp only [ite_true, logDerivative, photonDensity, unitMomenta]
    change _ * (c * _) = _
    ring
  · simp [hli]

/-- The derivatives of the product of the weights. -/
private theorem hasLineDerivAt_gaussianWeight (t u : Times) (y : RealMomenta U D)
    (i : U) (μ : Fin D) :
    HasLineDerivAt ℝ (gaussianWeight t u)
      (logDerivative t y i μ * gaussianWeight t u y) y (coordinate i μ) := by
  let f (l : U) (s : ℝ) := photonDensity ⟨u l, t l⟩ ((y + s • coordinate i μ) l)
  let df (l : U) := if l = i then logDerivative t y i μ * photonDensity ⟨u l, t l⟩ (y l) else 0
  have h (l : U) : HasDerivAt (f l) (df l) 0 := hasLineDerivAt_photonDensity t u y i l μ
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun l _ => h l)
  change HasDerivAt (fun s : ℝ => ∏ l : U, f l s) _ 0
  convert hp using 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [df, f, zero_smul, add_zero, ite_true, smul_eq_mul]
    rw [mul_left_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rfl
  · intro l _ hli
    simp [df, hli]

/-- The derivative of the weights times another component of the same momentum. -/
private theorem hasLineDerivAt_mul_gaussianWeight (t u : Times) (y : RealMomenta U D) (i : U)
    (μ ν : Fin D) (hne : ν ≠ μ) :
    HasLineDerivAt ℝ (fun y' => unitMomenta y' i ν * gaussianWeight t u y')
      (unitMomenta y i ν * logDerivative t y i μ * gaussianWeight t u y) y (coordinate i μ) := by
  have h := hasLineDerivAt_unitMomenta y i i μ ν
  have hw := hasLineDerivAt_gaussianWeight t u y i μ
  change HasDerivAt (fun s : ℝ => unitMomenta (y + s • coordinate i μ) i ν) _ _ at h
  change HasDerivAt (fun s : ℝ => gaussianWeight t u (y + s • coordinate i μ)) _ _ at hw
  change HasDerivAt (fun s : ℝ => unitMomenta (y + s • coordinate i μ) i ν *
    gaussianWeight t u (y + s • coordinate i μ)) _ _
  simpa [complexCoordinate, Pi.single_apply, hne, mul_assoc] using h.fun_mul hw

end WeightDerivative

section IntegrationByParts

variable {D : ℕ} [NeZero D] {U : Finset Photon}

variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- Integration by parts for the derivative of a closed word. -/
private theorem integral_mul_wordDerivative (R : GammaRep D 𝔄) (h₂ : R.lines.IsRegular)
    (t u : Times) (hok : ∀ i : Photon, (ScaledPhoton.mk (u i) (t i)).IsAdmissible)
    (v : List (Point 4)) (hv : IsClosedWord U v) (W : 𝔄) (i : U) (μ ν : Fin D) (hne : ν ≠ μ) :
    (∫ y, gaussianWeight t u y •
      (unitMomenta y i ν • wordDerivative R u v W y (complexCoordinate i μ))) =
    -(∫ y, gaussianWeight t u y •
      ((unitMomenta y i ν * logDerivative t y i μ) • restWord R u v W y)) := by
  let f (y : RealMomenta U D) := unitMomenta y i ν * gaussianWeight t u y
  let f' (y : RealMomenta U D) := unitMomenta y i ν * logDerivative t y i μ * gaussianWeight t u y
  let g := restWord (U := U) R u v W
  let g' (y : RealMomenta U D) := wordDerivative R u v W y (complexCoordinate i μ)
  have hu (l : Photon) : 0 < u l ∧ u l ≤ 1 := ⟨(hok l).1, (hok l).2.1⟩
  have hN := hasPolynomialGrowth_restWord R h₂ u hu v hv W
  have hdN := hasPolynomialGrowth_wordDerivative R h₂ u hu v hv W (complexCoordinate i μ)
  have hν := hasPolynomialGrowth_unitMomenta i ν
  have hμ := hasPolynomialGrowth_unitMomenta i μ
  have hlog : HasPolynomialGrowth (fun y : RealMomenta U D => logDerivative t y i μ) :=
    HasPolynomialGrowth.mul (hasPolynomialGrowth_const _) hμ
  have hweight (a : RealMomenta U D → ℂ) (b : RealMomenta U D → 𝔄)
      (ha : HasPolynomialGrowth a) (hb' : HasPolynomialGrowth b) :
      Integrable (fun y => (a y * gaussianWeight t u y) • b y) := by
    simpa only [smul_smul, smul_eq_mul, mul_comm] using
      integrable_gaussianWeight_smul t u hok (HasPolynomialGrowth.smul ha hb')
  have hf'g : Integrable (fun y => f' y • g y) :=
    hweight _ _ (HasPolynomialGrowth.mul hν hlog) hN
  have hfg' : Integrable (fun y => f y • g' y) := hweight _ _ hν hdN
  have hfg : Integrable (fun y => f y • g y) := hweight _ _ hν hN
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.lsmul ℝ ℂ) (v := coordinate i μ)
    hf'g hfg' hfg
    (fun y _ => hasLineDerivAt_mul_gaussianWeight t u y i μ ν hne)
    (fun y _ => hasLineDerivAt_restWord R h₂ u hu v hv W y i μ)
  simpa only [ContinuousLinearMap.lsmul_apply, f, f', g, g', smul_smul,
    smul_eq_mul, mul_comm _ (gaussianWeight t u _)] using h

/-- The rotation of all photon momenta in terms of the coordinate directions. -/
private theorem rotateMomentum_eq_sum (j : Fin D) (z : ComplexMomenta U D) :
    (fun i => rotateMomentum j (z i)) = Complex.I •
      (∑ i : U, (z i j • complexCoordinate i 0 - z i 0 • complexCoordinate i j)) := by
  have haxis (a : U → ℂ) (i : U) (μ ν : Fin D) :
      ((∑ l : U, a l • complexCoordinate l μ) : ComplexMomenta U D) i ν =
        if ν = μ then a i else 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [complexCoordinate, Pi.single_apply, mul_ite]
    · intro l _ hl
      simp [complexCoordinate, Ne.symm hl]
  ext i ν
  simp only [Finset.sum_sub_distrib, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, haxis,
    rotateMomentum_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> ring

/-- The weights are invariant under rotations, so the integral of the variation of a closed word
under a rotation of all photon momenta vanishes. -/
private theorem integral_wordDerivative_rotateMomentum [CompleteSpace 𝔄]
    (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0)
    (h₂ : R.lines.IsRegular) (t u : Times)
    (hok : ∀ i : Photon, (ScaledPhoton.mk (u i) (t i)).IsAdmissible) (v : List (Point 4))
    (hv : IsClosedWord U v) (W : 𝔄) :
    let F := fun y : RealMomenta U D =>
      gaussianWeight t u y • wordDerivative R u v W y (fun i => rotateMomentum j (unitMomenta y i))
    Integrable F ∧ (∫ y, F y) = 0 := by
  dsimp only
  let F (i : U) (μ ν : Fin D) (y : RealMomenta U D) :=
    gaussianWeight t u y • (unitMomenta y i ν • wordDerivative R u v W y (complexCoordinate i μ))
  have hF (i : U) (μ ν : Fin D) : Integrable (F i μ ν) :=
    integrable_gaussianWeight_smul t u hok
      (HasPolynomialGrowth.smul (hasPolynomialGrowth_unitMomenta i ν)
      (hasPolynomialGrowth_wordDerivative R h₂ u (fun l => ⟨(hok l).1, (hok l).2.1⟩)
        v hv W (complexCoordinate i μ)))
  have he (y : RealMomenta U D) :
      gaussianWeight t u y • wordDerivative R u v W y (fun i => rotateMomentum j (unitMomenta y i))
        =
        Complex.I • ∑ i : U, (F i 0 j y - F i j 0 y) := by
    rw [rotateMomentum_eq_sum, map_smul, smul_comm, map_sum, Finset.smul_sum]
    simp only [map_sub, map_smul, smul_sub, F]
  simp_rw [he]
  have hs (i : U) : Integrable (fun y => F i 0 j y - F i j 0 y) := (hF i 0 j).sub (hF i j 0)
  refine ⟨(integrable_finsetSum _ (fun i _ => hs i)).smul Complex.I, ?_⟩
  rw [integral_smul, integral_finsetSum _ (fun i _ => hs i)]
  suffices h : (∑ i : U, ∫ y, F i 0 j y - F i j 0 y) = 0 by rw [h, smul_zero]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [integral_sub (hF i 0 j) (hF i j 0)]
  change (∫ y, gaussianWeight t u y •
    (unitMomenta y i j • wordDerivative R u v W y (complexCoordinate i 0))) -
    (∫ y, gaussianWeight t u y •
    (unitMomenta y i 0 • wordDerivative R u v W y (complexCoordinate i j))) = 0
  rw [integral_mul_wordDerivative R h₂ t u hok v hv W i 0 j hj,
    integral_mul_wordDerivative R h₂ t u hok v hv W i j 0 (Ne.symm hj)]
  have hskew (y : RealMomenta U D) :
      unitMomenta y i j * logDerivative t y i 0 = unitMomenta y i 0 * logDerivative t y i j := by
    unfold logDerivative
    ring
  simp_rw [hskew, sub_self]

end IntegrationByParts

section Main

variable {D : ℕ} [NeZero D] {U : Finset Photon}

variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The infinitesimal rotation of a closed word rotates its lines and the matrix at the external
vertex; the photons are invariant. -/
private theorem infinitesimalRotation_contractedWord (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0)
    (v : List (Point 4)) (hv : IsClosedWord U v) (L : ℕ → 𝔄) (W : 𝔄) :
    infinitesimalRotation R j (contractedWord U v L W (fun _ => R.gamma)) =
      contractedWord U v (fun e => infinitesimalRotation R j (L e)) (infinitesimalRotation R j W)
      (fun _ k => inl (R.gamma k)) := by
  calc
    _ = contractedWord U v (fun e => infinitesimalRotation R j (L e)) (infinitesimalRotation R j W)
      (fun _ k => infinitesimalRotation R j (R.gamma k)) :=
      map_contractedWord (rotationHom R j).toRingHom U v L W (fun _ => R.gamma)
    _ = _ := sum_labelledProduct_rotate R j hj (pointOrder v)
      (lineMulPoint U v (fun e => infinitesimalRotation R j (L e)) (infinitesimalRotation R j W))
      (photonLabel U ∘ v.get) (countP_photonLabel hv)

/-- The infinitesimally rotated line is the line in dual numbers plus the variation under a
rotation of the momentum. -/
private theorem isAffineCombination_line (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0)
    (hR : R.lines.IsRegular) (K : Momentum D) (hK : IsInStrip 1 K) :
    IsAffineCombination 1 1 ((R.dualLines j).line K) (lineVariation R K (rotateMomentum j K))
    (infinitesimalRotation R j (R.lines.line K)) := by
  have h := rotationCommutator_line R j hj hR K hK
  simp only [IsAffineCombination, GammaRep.dualLines, lineVariation, dualPair,
    infinitesimalRotation_components, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
    add_zero, zero_add, one_smul, true_and]
  rw [← h]
  abel

/-- The same for a closed word, before the integration. -/
private theorem isAffineCombination_dualWord (R : GammaRep D 𝔄) (j : Fin D) (hj : j ≠ 0)
    (hR : R.lines.IsRegular) (u : Times) (hu : ∀ i : Photon, 0 < u i ∧ u i ≤ 1)
    (v : List (Point 4)) (hv : IsClosedWord U v) (W : 𝔄) (y : RealMomenta U D) :
    IsAffineCombination 1 1 (dualWord R j u v W y)
      (wordVariation R u v W y (fun i => rotateMomentum j (unitMomenta y i)))
      (infinitesimalRotation R j (restWord R u v W y)) := by
  unfold restWord
  rw [infinitesimalRotation_contractedWord R j hj v hv]
  unfold dualWord wordVariation
  change IsAffineCombination 1 1
    (contractedWord U v (fun e => (R.dualLines j).line (gapSum u v e y))
      (infinitesimalRotation R j W)
      (fun _ k => inl (R.gamma k))) _ _
  refine isAffineCombination_contractedWord U v ?_ ?_
  · intro e he
    rw [momentumSum_rotateMomentum]
    exact isAffineCombination_line R j hj hR (gapSum u v e y)
      (isInStrip_momentumSum u hu (openPhotons_nonempty hv he) y)
  · simp [IsAffineCombination, infinitesimalRotation_components]

/-- **Rotations**: in dual numbers the integral of a closed word is the infinitesimal rotation of
the integral of the closed word. -/
theorem GammaRep.closedWordIntegral_rotation [FiniteDimensional ℂ 𝔄] (hD : Even D)
    (R : GammaRep D 𝔄) (j : Fin D)
    (hj : j ≠ 0) (t : Times) (ht : t ∈ orth Photon) (u : Times) (hu : u ∈ unitScales)
    (U : Finset Photon) (v : List (Point 4)) (hv : IsClosedWord U v) (W : 𝔄) :
    closedWordIntegral (R.dualLines j) t u U 0 v (infinitesimalRotation R j W) =
      infinitesimalRotation R j (closedWordIntegral R.lines t u U 0 v W) := by
  let _ : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  have hok (i : Photon) : (ScaledPhoton.mk (u i) (t i)).IsAdmissible :=
    ⟨mem_orth.1 hu.2 i, (hu.1 i).2, mem_orth.1 ht i⟩
  have hu' (i : Photon) : 0 < u i ∧ u i ≤ 1 := ⟨(hok i).1, (hok i).2.1⟩
  have hline := (isRegular_lines hD R).1
  let f (y : RealMomenta U D) := gaussianWeight t u y • restWord R u v W y
  let F (y : RealMomenta U D) := gaussianWeight t u y • dualWord R j u v W y
  have hf : Integrable f :=
    integrable_gaussianWeight_smul t u hok (hasPolynomialGrowth_restWord R hline u hu' v hv W)
  have hF : Integrable F :=
    integrable_gaussianWeight_smul t u hok (hasPolynomialGrowth_dualWord R j hline u hu' v hv W)
  let d (y : RealMomenta U D) :=
    gaussianWeight t u y • wordDerivative R u v W y (fun i => rotateMomentum j (unitMomenta y i))
  obtain ⟨hd, hzero⟩ : Integrable d ∧ (∫ y, d y) = 0 :=
    integral_wordDerivative_rotateMomentum R j hj hline t u hok v hv W
  have hkernel (y : RealMomenta U D) := isAffineCombination_dualWord R j hj hline u hu' v hv W y
  have hfirst (y : RealMomenta U D) : fstCLM (F y) = f y := by
    change (gaussianWeight t u y • dualWord R j u v W y).fst = f y
    simpa only [TrivSqZeroExt.fst_smul, infinitesimalRotation_components, f] using
      congrArg (fun a : 𝔄 => gaussianWeight t u y • a) (hkernel y).1
  have hsecond (y : RealMomenta U D) :
      sndCLM (F y) + d y = rotationCommutator R j (f y) := by
    change (gaussianWeight t u y • dualWord R j u v W y).snd + d y = _
    simpa only [TrivSqZeroExt.snd_smul, infinitesimalRotation_components, one_smul, smul_add,
      f, d, map_smul, wordDerivative, LinearMap.coe_mk, AddHom.coe_mk] using
      congrArg (fun a : 𝔄 => gaussianWeight t u y • a) (hkernel y).2.2
  rw [closedWordIntegral_eq_integral, closedWordIntegral_eq_integral]
  change (∫ y, F y) = infinitesimalRotation R j (∫ y, f y)
  apply TrivSqZeroExt.ext
  · change fstCLM (∫ y, F y) = _
    rw [← fstCLM.integral_comp_comm hF]
    simp only [hfirst, infinitesimalRotation_components]
  · change sndCLM (∫ y, F y) = _
    rw [← sndCLM.integral_comp_comm hF, (infinitesimalRotation_components R j _).2,
      ← (rotationCommutator R j).integral_comp_comm hf]
    have hcomm := integral_add (sndCLM.integrable_comp hF) hd
    simp_rw [hsecond, hzero, add_zero] at hcomm
    exact hcomm.symm

end Main

end

end QED.FourLoop.GroupV.SoftLimit
