/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtNumLinkOne
public import QED.ChainProof.SetECtLineTwo
import Mathlib.Tactic.FinCases

/-!
# The two-loop counterterm graphs and their numerators

For the two-loop skeleton `(s, j)` with a level-`0` counterterm: `value_seTwoG`, `value_seTwoF'`
write the graded value as the integral of `linkIntegrand` in the routing
`class5LoopMatrix (innerRep s j)`; `link_seTwoG`, `link_seTwoF` identify the soft Pauli projection
of this integrand at `ε = 0`, with loop momenta `m ℓ`, as `linkTwoK Q k₁ k₂` times the numerators
`seCtTwoG s j v`, `seCtTwoF s j l` at the photon momenta `k₁`, `k₂`, which are the rows `4`, `5` of
the routing applied to `ℓ` (`phTwo`).
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.TwoLoop.Enumeration
open QED.Dirac QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open QED.Algebra.DiracTrace (dotV)
open QED.ChainProof.SetECtLine

namespace QED.ChainProof.SetECtNumLink

open QED.TwoLoop.Insertion (photonScalar)
open QED.ChainProof.SetEEnum QED.ChainProof.SetESplit QED.ChainProof.SetCLink
open QED.Integration.TwoLoop (class5LoopMatrix)

/-- The factor of the two-loop graphs, for the photon momenta `m k₁`, `m k₂`. -/
noncomputable def linkTwoK (Q : Params) (k₁ k₂ : Fin 4 → ℝ) : ℂ :=
  -I * (Q.e : ℂ) ^ 5 * ((2 * Real.pi) ^ 8 * (Q.m : ℂ) ^ 4)⁻¹ * (linkPhot Q k₁ * linkPhot Q k₂)

/-- The momentum of the photon `c`. -/
def phTwo (s : Fin 2) (j : Fin 3) (ℓ : Fin 2 → Fin 4 → ℝ) (c : Fin 2) : Fin 4 → ℝ :=
  ∑ t, class5LoopMatrix (innerRep s j) (![4, 5] c) t • ℓ t

/-- The momentum of the skeleton line `i`. -/
def elTwo (s : Fin 2) (j : Fin 3) (ℓ : Fin 2 → Fin 4 → ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  restU + ∑ t, class5LoopMatrix (innerRep s j) (Fin.castLE (by decide) i) t • ℓ t

theorem seCtSeg2_predAbove : ∀ s j i, seCtSeg2 s (j.predAbove i) =
    ![![![2, 2, 3, 4], ![2, 3, 3, 4], ![2, 3, 4, 4]],
      ![![2, 2, 3, 2], ![2, 3, 3, 2], ![2, 3, 2, 2]]] s j i := by decide

/-- The routing is the one of the numerators: `p - k₁`, `p - k₁ - k₂`, and `p - k₂` or `p - k₁`. -/
theorem seCtQ2_phTwo (s : Fin 2) (j : Fin 3) (ℓ : Fin 2 → Fin 4 → ℝ) (i : Fin 4) :
    seCtQ2 s j (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1)) i = cx (elTwo s j ℓ i) := by
  unfold seCtQ2 seCtMom2
  rw [← cx_restU, seCtSeg2_predAbove]
  funext μ
  fin_cases s <;> fin_cases j <;> fin_cases i <;>
    simp [cx, phTwo, elTwo, innerRep, class5LoopMatrix, Fin.sum_univ_two] <;> ring

/-! ### The two-loop line -/

/-- The vertices of the two-loop line. -/
noncomputable def twoVert (s : Fin 2) (j : Fin 3) (w : Fin 5 → ℂ) (r : Fin 2 → Fin 4)
    (μ : Fin 4) (i : Fin 5) : SeCtDual :=
  TrivSqZeroExt.inl (w i • seCtVertex (seCtOrd2 s) j r μ i)

theorem seCtLine_two (s : Fin 2) (j : Fin 3) (w : Fin 5 → ℂ) (S : Fin 4 → SeCtDual)
    (r : Fin 2 → Fin 4) (μ : Fin 4) :
    seCtLine (seCtOrd2 s) j w S r μ =
      twoVert s j w r μ 4 * S 3 * twoVert s j w r μ 3 * S 2 * twoVert s j w r μ 2 * S 1 *
        twoVert s j w r μ 1 * S 0 * twoVert s j w r μ 0 := by
  simp only [seCtLine, List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

/-- The merging of an insertion on the two-loop line. -/
theorem dualProd_two_insert (l : Fin 4) (α b x : ℂ) (hb : b * x = -1) (G : Fin 6 → SeCtDual)
    (g : Fin 5 → SeCtDual) (E : Fin 5 → SeCtDual) (P : Fin 4 → SeCtDual) (X : SeCtDual)
    (T : Fin 4 → SeCtDual) (hT : T l = -(P l * X * P l)) (hT' : ∀ i, i ≠ l → T i = P i)
    (hG : ∀ i, G ((seIns l).succAbove i) = α • g i) (hX : G (seIns l) = x • X)
    (hE : ∀ i, E i = b • P (l.predAbove i)) :
    dualProd 5 G E = (α ^ 5 * b ^ 4) •
      (g 4 * T 3 * g 3 * T 2 * g 2 * T 1 * g 1 * T 0 * g 0) := by
  have h0 := hG 0; have h1 := hG 1; have h2 := hG 2; have h3 := hG 3; have h4 := hG 4
  have e0 := hE 0; have e1 := hE 1; have e2 := hE 2; have e3 := hE 3; have e4 := hE 4
  have t0 := hT' 0; have t1 := hT' 1; have t2 := hT' 2; have t3 := hT' 3
  have hs : α ^ 5 * b ^ 5 * x = -(α ^ 5 * b ^ 4) := by linear_combination α ^ 5 * b ^ 4 * hb
  change G 5 * E 4 * G 4 * E 3 * G 3 * E 2 * G 2 * E 1 * G 1 * E 0 * G 0 = _
  fin_cases l
  · change G 0 = _ at h0; change G 2 = _ at h1; change G 3 = _ at h2; change G 4 = _ at h3
    change G 5 = _ at h4; change G 1 = _ at hX
    change E 0 = b • P 0 at e0; change E 1 = b • P 0 at e1; change E 2 = b • P 1 at e2
    change E 3 = b • P 2 at e3; change E 4 = b • P 3 at e4; change T 0 = -(P 0 * X * P 0) at hT
    rw [h0, h1, h2, h3, h4, hX, e0, e1, e2, e3, e4, hT, t1 (by decide), t2 (by decide),
      t3 (by decide)]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, mul_neg, smul_neg]
    rw [← neg_smul, ← hs]
    congr 1; ring
  · change G 0 = _ at h0; change G 1 = _ at h1; change G 3 = _ at h2; change G 4 = _ at h3
    change G 5 = _ at h4; change G 2 = _ at hX
    change E 0 = b • P 0 at e0; change E 1 = b • P 1 at e1; change E 2 = b • P 1 at e2
    change E 3 = b • P 2 at e3; change E 4 = b • P 3 at e4; change T 1 = -(P 1 * X * P 1) at hT
    rw [h0, h1, h2, h3, h4, hX, e0, e1, e2, e3, e4, hT, t0 (by decide), t2 (by decide),
      t3 (by decide)]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, mul_neg, smul_neg]
    rw [← neg_smul, ← hs]
    congr 1; ring
  · change G 0 = _ at h0; change G 1 = _ at h1; change G 2 = _ at h2; change G 4 = _ at h3
    change G 5 = _ at h4; change G 3 = _ at hX
    change E 0 = b • P 0 at e0; change E 1 = b • P 1 at e1; change E 2 = b • P 2 at e2
    change E 3 = b • P 2 at e3; change E 4 = b • P 3 at e4; change T 2 = -(P 2 * X * P 2) at hT
    rw [h0, h1, h2, h3, h4, hX, e0, e1, e2, e3, e4, hT, t0 (by decide), t1 (by decide),
      t3 (by decide)]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, mul_neg, smul_neg]
    rw [← neg_smul, ← hs]
    congr 1; ring
  · change G 0 = _ at h0; change G 1 = _ at h1; change G 2 = _ at h2; change G 3 = _ at h3
    change G 5 = _ at h4; change G 4 = _ at hX
    change E 0 = b • P 0 at e0; change E 1 = b • P 1 at e1; change E 2 = b • P 2 at e2
    change E 3 = b • P 3 at e3; change E 4 = b • P 3 at e4; change T 3 = -(P 3 * X * P 3) at hT
    rw [h0, h1, h2, h3, h4, hX, e0, e1, e2, e3, e4, hT, t0 (by decide), t1 (by decide),
      t2 (by decide)]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, neg_mul, mul_neg, smul_neg]
    rw [← neg_smul, ← hs]
    congr 1; ring

/-- The factors of the two-loop graphs combine to `linkTwoK`. -/
theorem twoK_eq (Q : Params) (hm : Q.m ≠ 0) (k₁ k₂ : Fin 4 → ℝ) (h₁ : dotV (cx k₁) (cx k₁) ≠ 0)
    (h₂ : dotV (cx k₂) (cx k₂) ≠ 0) (T : ℂ) :
    (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ * ((1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • k₁) *
        ((1 / I) * photonScalar Q.mγ Q.Λ 0 (Q.m • k₂))) * ((I * Q.e) ^ 5 * propB Q ^ 4) * T =
      linkTwoK Q k₁ k₂ * ((dotV (cx k₁) (cx k₁) * dotV (cx k₂) (cx k₂))⁻¹ * T) := by
  have hm' : (Q.m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : I ≠ 0 := I_ne_zero
  have hI2 : I ^ 2 = -1 := I_sq
  unfold linkTwoK linkPhot propB
  push_cast
  field_simp
  linear_combination photonScalar Q.mγ Q.Λ 0 (Q.m • k₁) * photonScalar Q.mγ Q.Λ 0 (Q.m • k₂) *
    (Q.e : ℂ) ^ 5 * T * hI2

variable {n : ℕ} {κ : Fin (n + 1) → Wick.VertexKind}

/-- The routing data of a two-loop graph: position `i` of the electron line is the skeleton line
`pos i`. -/
structure TwoRoute {C : Contraction 1 1 κ} (O : OpenData C 2) (row : Line C → Fin 2 → ℤ)
    (ext : Line C → Fin 2 → ℤ) (s : Fin 2) (j : Fin 3) (pos : Fin n → Fin 4) : Prop where
  hside : ∀ i, ext (.inl (O.line i)) = if decide (j.val < (pos i).val) then ![0, 1] else ![1, 0]
  hphot : ∀ c, ext (.inr (O.phot c)) = ![0, 0]
  hrow : ∀ i, row (.inl (O.line i)) =
    class5LoopMatrix (innerRep s j) (Fin.castLE (by decide) (pos i))
  hrow' : ∀ c, row (.inr (O.phot c)) = class5LoopMatrix (innerRep s j) (![4, 5] c)

theorem coef_two (j : Fin 3) (i : Fin 4) :
    ((OpenData.coef (decide (j.val < i.val)) : ℝ) : ℂ) = seCtCoeff j i := by
  unfold OpenData.coef seCtCoeff
  by_cases h : i.val ≤ j.val
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

/-- The two-loop form of `OpenData.linkProj_eq_seCtTrace`. -/
theorem link_two {C : Contraction 1 1 κ} {O : OpenData C 2} {row : Line C → Fin 2 → ℤ}
    {ext : Line C → Fin 2 → ℤ} {s : Fin 2} {j : Fin 3} {pos : Fin n → Fin 4}
    (R : TwoRoute O row ext s j pos) (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (ℓ : Fin 2 → Fin 4 → ℝ) (hk : ∀ c, dotV (cx (phTwo s j ℓ c)) (cx (phTwo s j ℓ c)) ≠ 0)
    (hD : ∀ i, dotV (cx (elTwo s j ℓ i)) (cx (elTwo s j ℓ i)) + 1 ≠ 0) (w : Fin 5 → ℂ)
    (ν : Fin 4 → ℕ)
    (h : ∀ a μ r, O.dualLine Q (fun i => OpenData.coef (decide (j.val < (pos i).val)))
        (fun i => elTwo s j ℓ (pos i)) a μ r =
      ((I * Q.e) ^ 5 * propB Q ^ 4) • seCtLine (seCtOrd2 s) j w
        (fun i => seCtSlot Q.δ₂ Q.δm (seCtCoeff j i) (cx (elTwo s j ℓ i)) a (ν i)) r μ) :
    linkProj Q.m (linkIntegrand Q C row ext fun t => Q.m • ℓ t) =
      linkTwoK Q (phTwo s j ℓ 0) (phTwo s j ℓ 1) *
        seCtTwo s j w ν Q.δ₂ Q.δm (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1)) := by
  rw [O.linkProj_eq_seCtTrace Q hm hε row ext ℓ (fun i => decide (j.val < (pos i).val))
    (fun i => elTwo s j ℓ (pos i)) (phTwo s j ℓ) R.hside R.hphot (fun i => by rw [R.hrow]; rfl)
    (fun c => by rw [R.hrow']; rfl) (fun i => hD _) (seCtOrd2 s) j w _ _ h,
    Fin.prod_univ_two, twoK_eq Q hm _ _ (hk 0) (hk 1)]
  simp only [seCtTwo, seCtQ2_phTwo]

/-- The labels of the photon vertices. -/
theorem lab_eq {C : Contraction 1 1 κ} (O : OpenData C 2) {s : Fin 2} {j : Fin 3}
    {f : Fin 5 → Fin (n + 1)} (hx : ∀ i, O.ord (f i) = O.x0.1 ↔ i.val = j.val + 1)
    (ht : ∀ i : Fin 5, i.val ≠ j.val + 1 → O.tag (O.ord (f i)) = seCtOrd2 s (j.succ.predAbove i))
    (r : Fin 2 → Fin 4) (μ : Fin 4) (i : Fin 5) :
    gamma (O.lab μ r (O.ord (f i))) = seCtVertex (seCtOrd2 s) j r μ i := by
  unfold OpenData.lab seCtVertex
  by_cases h : i.val = j.val + 1
  · rw [ite_eq_left ((hx i).2 h), ite_eq_left h]
  · rw [ite_eq_right (mt (hx i).1 h), ite_eq_right h, ht i h]

/-- **No insertion.** -/
theorem link_two_zero {κ : Fin 5 → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C 2}
    {row : Line C → Fin 2 → ℤ} {ext : Line C → Fin 2 → ℤ} {s : Fin 2} {j : Fin 3}
    (R : TwoRoute O row ext s j id) (hx : ∀ i, O.ord i = O.x0.1 ↔ i.val = j.val + 1)
    (ht : ∀ i : Fin 5, i.val ≠ j.val + 1 → O.tag (O.ord i) = seCtOrd2 s (j.succ.predAbove i))
    (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (ℓ : Fin 2 → Fin 4 → ℝ) (hk : ∀ c, dotV (cx (phTwo s j ℓ c)) (cx (phTwo s j ℓ c)) ≠ 0)
    (hD : ∀ i, dotV (cx (elTwo s j ℓ i)) (cx (elTwo s j ℓ i)) + 1 ≠ 0) (w : Fin 5 → ℂ)
    (hw : ∀ i, IsWeight Q (κ (O.ord i)) (w i)) :
    linkProj Q.m (linkIntegrand Q C row ext fun t => Q.m • ℓ t) =
      linkTwoK Q (phTwo s j ℓ 0) (phTwo s j ℓ 1) *
        seCtTwo s j w 0 Q.δ₂ Q.δm (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1)) := by
  refine link_two R Q hm hε ℓ hk hD w 0 fun a μ r => ?_
  have hG : ∀ i c q, vtxD Q (κ (O.ord i)) (O.lab μ r (O.ord i)) c q a =
      (I * Q.e) • twoVert s j w r μ i := fun i c q => by
    have h := lab_eq O (f := id) hx ht r μ i
    change gamma (O.lab μ r (O.ord i)) = _ at h
    rw [vtxD_of_isWeight (hw i), h]; rfl
  rw [seCtLine_two]
  unfold OpenData.dualLine
  simp only [hG, coef_two]
  change (I * Q.e) • twoVert s j w r μ 4 * (propB Q • seCtProp (seCtCoeff j 3) _ a) *
    (I * Q.e) • twoVert s j w r μ 3 * (propB Q • seCtProp (seCtCoeff j 2) _ a) *
    (I * Q.e) • twoVert s j w r μ 2 * (propB Q • seCtProp (seCtCoeff j 1) _ a) *
    (I * Q.e) • twoVert s j w r μ 1 * (propB Q • seCtProp (seCtCoeff j 0) _ a) *
      (I * Q.e) • twoVert s j w r μ 0 = _ • (_ * seCtProp (seCtCoeff j 3) _ a * _ *
        seCtProp (seCtCoeff j 2) _ a * _ * seCtProp (seCtCoeff j 1) _ a * _ *
        seCtProp (seCtCoeff j 0) _ a * _)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  ring

/-- **One insertion on the line `l`.** -/
theorem link_two_insert {κ : Fin 6 → Wick.VertexKind} {C : Contraction 1 1 κ} {O : OpenData C 2}
    {row : Line C → Fin 2 → ℤ} {ext : Line C → Fin 2 → ℤ} {s : Fin 2} {j : Fin 3} (l : Fin 4)
    (R : TwoRoute O row ext s j l.predAbove)
    (hx : ∀ i, O.ord ((seIns l).succAbove i) = O.x0.1 ↔ i.val = j.val + 1)
    (ht : ∀ i : Fin 5, i.val ≠ j.val + 1 →
      O.tag (O.ord ((seIns l).succAbove i)) = seCtOrd2 s (j.succ.predAbove i))
    (hct : κ (O.ord (seIns l)) = .fermionCt) (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0)
    (ℓ : Fin 2 → Fin 4 → ℝ) (hk : ∀ c, dotV (cx (phTwo s j ℓ c)) (cx (phTwo s j ℓ c)) ≠ 0)
    (hD : ∀ i, dotV (cx (elTwo s j ℓ i)) (cx (elTwo s j ℓ i)) + 1 ≠ 0) (w : Fin 5 → ℂ)
    (hw : ∀ i, IsWeight Q (κ (O.ord ((seIns l).succAbove i))) (w i)) :
    linkProj Q.m (linkIntegrand Q C row ext fun t => Q.m • ℓ t) =
      linkTwoK Q (phTwo s j ℓ 0) (phTwo s j ℓ 1) *
        seCtTwo s j w (Pi.single l 1) Q.δ₂ Q.δm (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1)) := by
  refine link_two R Q hm hε ℓ hk hD w _ fun a μ r => ?_
  have hG : ∀ i c q, vtxD Q (κ (O.ord ((seIns l).succAbove i)))
      (O.lab μ r (O.ord ((seIns l).succAbove i))) c q a =
      (I * Q.e) • twoVert s j w r μ i := fun i c q => by
    rw [vtxD_of_isWeight (hw i), lab_eq O (f := (seIns l).succAbove) hx ht]; rfl
  have hX : ∀ ν, vtxD Q (κ (O.ord (seIns l))) ν
      (OpenData.prev (-1 / 2) (fun i => OpenData.coef (decide (j.val < (l.predAbove i).val)))
        (seIns l))
      (OpenData.prev restU (fun i : Fin 5 => elTwo s j ℓ (l.predAbove i)) (seIns l)) a =
      (-I * Q.m) • seCtIns Q.δ₂ Q.δm (seCtCoeff j l) (cx (elTwo s j ℓ l)) a := fun ν => by
    rw [hct, mul_smul, ← coef_two]
    fin_cases l <;> rfl
  rw [seCtLine_two]
  exact dualProd_two_insert l (I * Q.e) (propB Q) (-I * Q.m) (propB_mul hm) _ (twoVert s j w r μ)
    _ (fun i => seCtProp (seCtCoeff j i) (cx (elTwo s j ℓ i)) a) _
    (fun i => seCtSlot Q.δ₂ Q.δm (seCtCoeff j i) (cx (elTwo s j ℓ i)) a
      ((Pi.single l 1 : Fin 4 → ℕ) i))
    (by simp [seCtSlot]) (fun i hi => by simp [seCtSlot, hi]) (fun i => hG i _ _) (hX _)
    fun i => by rw [← coef_two]; rfl

/-! ### `seTwoG` -/

/-- The photon line at each position of the skeleton `(s, j)`; `0` at the external photon. -/
def tagTwo (s : Fin 2) (j : Fin 3) (t : Fin 5) : Fin 2 := seCtOrd2 s (j.succ.predAbove t)

/-- The open-line data of `seTwoG s j v`. -/
def openTwoG (s : Fin 2) (j : Fin 3) (v : Fin 5) : OpenData (seTwoG s j v) 2 where
  ord := 1
  line i := ⟨⟨i.succ, seKG_ne v _⟩, by revert s j v i; decide +kernel⟩
  phot c := ⟨seSlotG v (sePos2 j (seChord2 s c).1), by revert s j v c; decide +kernel⟩
  x0 := seSlotG v (seExt2 j)
  tag := tagTwo s j
  hκ := seKG_ne v
  h0 := by revert v; decide
  hcyc := by revert s j v; decide +kernel
  hline := by revert s j v; decide +kernel
  hhead _ := rfl
  htail := by revert s j v; decide +kernel
  hout := by revert s j v; decide +kernel
  hin := by revert s j v; decide +kernel
  hphot := by revert s j v; decide +kernel
  hx0 := by revert s j v; decide +kernel
  hslot := by revert s j v; decide +kernel
  htail' := by revert s j v; decide +kernel
  hhead' := by revert s j v; decide +kernel
  hcov := by revert s j v; decide +kernel

/-- The line of the two-loop class that carries the line `f` of `seTwoG s j v`. -/
def idxTwoG {s : Fin 2} {j : Fin 3} {v : Fin 5} (f : Line (seTwoG s j v)) : Fin 6 :=
  match f with
  | .inl f => ⟨f.1.1.1 - 1, by have := f.1.1.2; omega⟩
  | .inr g => if g.1.1.1 = 0 then 4 else 5

theorem inflow_rowTwoG : ∀ s j v t r, inflowZ (seTwoG s j v)
    (fun f => class5LoopMatrix (innerRep s j) (idxTwoG f) r) t = 0 := by decide +kernel

theorem inflow_extTwoG : ∀ s j v t r, inflowZ (seTwoG s j v)
    (fun f => extTwo j (idxTwoG f) r) t + extZ (seTwoG s j v) t r = 0 := by decide +kernel

theorem loopCount_seTwoG : ∀ s j v, loopCount (seTwoG s j v) = 2 := by
  simp only [loopCount_eq_card]
  decide +kernel

theorem det_rowTwoG_aux : ∀ s j v, ∀ f g : Line (seTwoG s j v),
    ¬ (IsChord f ∧ IsChord g ∧ f.label ≠ g.label) ∨
    IsUnit (class5LoopMatrix (innerRep s j) (idxTwoG f) 0 *
        class5LoopMatrix (innerRep s j) (idxTwoG g) 1 -
      class5LoopMatrix (innerRep s j) (idxTwoG f) 1 *
        class5LoopMatrix (innerRep s j) (idxTwoG g) 0) := by
  simp only [Int.isUnit_iff]
  intro s j v
  fin_cases s <;> fin_cases j <;> fin_cases v <;> decide +kernel

theorem det_rowTwoG (s : Fin 2) (j : Fin 3) (v : Fin 5) (e : Fin 2 → Line (seTwoG s j v))
    (he : Function.Injective e) (hc : ∀ r, IsChord (e r)) :
    IsUnit (Matrix.of fun r t => class5LoopMatrix (innerRep s j) (idxTwoG (e r)) t).det := by
  rw [Matrix.det_fin_two]
  refine (det_rowTwoG_aux s j v (e 0) (e 1)).resolve_left (not_not.2 ⟨hc 0, hc 1, fun h => ?_⟩)
  have h01 : (0 : Fin 2) = 1 := he (QED.TwoLoop.Chord.label_injective h)
  exact absurd h01 (by decide)

/-- **The value of `seTwoG s j v`.** -/
theorem value_seTwoG (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (s : Fin 2) (j : Fin 3) (v : Fin 5) (n : ℕ)
    (p' p : Fin 4 → ℝ) (μ a b : Fin 4) :
    SetCPauli.clsVal P Φ D (seTwoG s j v) (fun _ => n) p' p μ a b =
      QED.TwoLoop.jointEnergyFirstIntegral 2 fun ℓ =>
        linkIntegrand (ctParamsLevel P Φ D n) (seTwoG s j v)
          (fun f => class5LoopMatrix (innerRep s j) (idxTwoG f)) (fun f => extTwo j (idxTwoG f)) ℓ
          p' p μ a b :=
  clsVal_eq_integral P Φ D _ (openTwoG s j v).hcyc n (loopCount_seTwoG s j v)
    (inflow_rowTwoG s j v) (inflow_extTwoG s j v) (det_rowTwoG s j v) p' p μ a b

theorem routeTwoG (s : Fin 2) (j : Fin 3) (v : Fin 5) :
    TwoRoute (openTwoG s j v) (fun f => class5LoopMatrix (innerRep s j) (idxTwoG f))
      (fun f => extTwo j (idxTwoG f)) s j id :=
    ⟨by revert s j v; decide +kernel, by revert s j v; decide +kernel,
      by revert s j v; decide +kernel, by revert s j v; decide +kernel⟩

/-- **`seTwoG s j v` has the numerator `seCtTwoG s j v`.** -/
theorem link_seTwoG (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (s : Fin 2) (j : Fin 3)
    (v : Fin 5) (ℓ : Fin 2 → Fin 4 → ℝ)
    (hk : ∀ c, dotV (cx (phTwo s j ℓ c)) (cx (phTwo s j ℓ c)) ≠ 0)
    (hD : ∀ i, dotV (cx (elTwo s j ℓ i)) (cx (elTwo s j ℓ i)) + 1 ≠ 0) :
    linkProj Q.m (linkIntegrand Q (seTwoG s j v)
        (fun f => class5LoopMatrix (innerRep s j) (idxTwoG f)) (fun f => extTwo j (idxTwoG f))
        fun t => Q.m • ℓ t) =
      linkTwoK Q (phTwo s j ℓ 0) (phTwo s j ℓ 1) *
        seCtTwoG s j v Q.δ₁ (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1)) := by
  refine (link_two_zero (routeTwoG s j v) (by clear hk hD; revert s j v; decide +kernel)
    (fun _ _ => rfl) Q hm hε ℓ hk hD (Function.update 1 v (Q.δ₁ : ℂ)) fun i => ?_).trans ?_
  · by_cases h : i = v
    · subst h
      exact .inr ⟨by simp [openTwoG, seKG], by simp⟩
    · exact .inl ⟨by simp [openTwoG, seKG, h], by simp [h]⟩
  · simp [seCtTwoG, seCtTwo, seCtSlot]

/-! ### `seTwoF` -/

/-- The open-line data of `seTwoF s j l`. -/
def openTwoF (s : Fin 2) (j : Fin 3) (l : Fin 4) : OpenData (seTwoF s j l) 2 where
  ord := 1
  line := lineTwo s j l
  phot := photTwo s j l
  x0 := seSlotF l (seExt2 j)
  tag t := tagTwo s j (l.succ.predAbove t)
  hκ := seKF_ne l
  h0 := by revert l; decide
  hcyc := cycle_seTwoF s j l
  hline := lineTwo_bijective s j l
  hhead _ := rfl
  htail := lineTwo_tail s j l
  hout := out_seTwoF s j l
  hin := in_seTwoF s j l
  hphot := photTwo_bijective s j l
  hx0 := by revert s j l; decide +kernel
  hslot := by revert s j l; decide +kernel
  htail' := by revert s j l; decide +kernel
  hhead' := by revert s j l; decide +kernel
  hcov := by revert s j l; decide +kernel

/-- **The value of `seTwoF s j l`.** -/
theorem value_seTwoF' (P : Params) {F : Type} [Fintype F] [DecidableEq F] (Φ : Lepton.Flavors F)
    (D : Graded.Counterterms F) (s : Fin 2) (j : Fin 3) (l : Fin 4) (n : ℕ)
    (p' p : Fin 4 → ℝ) (μ a b : Fin 4) :
    SetCPauli.clsVal P Φ D (seTwoF s j l) (fun _ => n) p' p μ a b =
      QED.TwoLoop.jointEnergyFirstIntegral 2 fun ℓ =>
        linkIntegrand (ctParamsLevel P Φ D n) (seTwoF s j l)
          (fun f => class5LoopMatrix (innerRep s j) (idxTwo f)) (fun f => extTwo j (idxTwo f)) ℓ
          p' p μ a b :=
  clsVal_eq_integral P Φ D _ (cycle_seTwoF s j l) n (loopCount_seTwoF s j l)
    (inflowZ_rowTwo s j l) (inflowZ_extTwo s j l) (det_rowTwo s j l) p' p μ a b

theorem routeTwoF (s : Fin 2) (j : Fin 3) (l : Fin 4) :
    TwoRoute (openTwoF s j l) (fun f => class5LoopMatrix (innerRep s j) (idxTwo f))
      (fun f => extTwo j (idxTwo f)) s j l.predAbove :=
    ⟨by revert s j l; decide +kernel, by revert s j l; decide +kernel,
      by revert s j l; decide +kernel, by revert s j l; decide +kernel⟩

/-- **`seTwoF s j l` has the numerator `seCtTwoF s j l`.** -/
theorem link_seTwoF (Q : Params) (hm : Q.m ≠ 0) (hε : Q.ε = 0) (s : Fin 2) (j : Fin 3)
    (l : Fin 4) (ℓ : Fin 2 → Fin 4 → ℝ)
    (hk : ∀ c, dotV (cx (phTwo s j ℓ c)) (cx (phTwo s j ℓ c)) ≠ 0)
    (hD : ∀ i, dotV (cx (elTwo s j ℓ i)) (cx (elTwo s j ℓ i)) + 1 ≠ 0) :
    linkProj Q.m (linkIntegrand Q (seTwoF s j l)
        (fun f => class5LoopMatrix (innerRep s j) (idxTwo f)) (fun f => extTwo j (idxTwo f))
        fun t => Q.m • ℓ t) =
      linkTwoK Q (phTwo s j ℓ 0) (phTwo s j ℓ 1) *
        seCtTwoF s j l Q.δ₂ Q.δm (cx (phTwo s j ℓ 0)) (cx (phTwo s j ℓ 1)) := by
  exact link_two_insert l (routeTwoF s j l) (by clear hk hD; revert s j l; decide +kernel)
    (by clear hk hD; revert s j l; decide +kernel) (by clear hk hD; revert s j l; decide +kernel)
    Q hm hε ℓ hk hD 1 fun i => .inl ⟨by clear hk hD; revert s j l i; decide +kernel, rfl⟩

end QED.ChainProof.SetECtNumLink

end
