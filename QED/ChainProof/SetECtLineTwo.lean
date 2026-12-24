/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtLineAmp
public import QED.ChainProof.SetECtLineRoute
public import QED.ChainProof.SetESplit
public import QED.ChainProof.SetCLimCtD
public import QED.TwoLoop.EnumerationDecide
public import QED.TwoLoop.LimitCovarianceOpen

/-!
# The two-loop graphs with a `fermionCt`: the integrand
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.TwoLoop.Enumeration

namespace QED.ChainProof.SetECtLine

open QED.ChainProof.SetEEnum QED.ChainProof.SetESplit QED.ChainProof.SetCPauli
open QED.Integration.TwoLoop (class5LoopMatrix castLoopMatrix lineMomentum)
open QED.TwoLoop.Bridge (extMomenta)

/-- The line of the two-loop class that carries the line `f` of `seTwoF s j l`. -/
def idxTwo {s : Fin 2} {j : Fin 3} {l : Fin 4} (f : Line (seTwoF s j l)) : Fin 6 :=
  match f with
  | .inl f => if f.1.1.1 ≤ l.1 + 1 then ⟨f.1.1.1 - 1, by have := f.1.1.2; omega⟩
      else ⟨f.1.1.1 - 2, by have := f.1.1.2; omega⟩
  | .inr g => if g.1.1.1 = 0 then 4 else 5

/-- The coefficients of `p`, `p'` in the external momenta of the class `innerRep s j`. -/
def extTwo (j : Fin 3) (i : Fin 6) : Fin 2 → ℤ :=
  if 4 ≤ i.1 then ![0, 0] else if i.1 ≤ j.1 then ![1, 0] else ![0, 1]

theorem extMomenta_innerRep (s : Fin 2) (j : Fin 3) (p p' : Fin 4 → ℝ) (i : Fin 6) :
    extMomenta (innerRep s j) p p' i = extTwo j i 0 • p + extTwo j i 1 • p' := by
  fin_cases s <;> fin_cases j <;> fin_cases i <;>
    simp [innerRep, extMomenta, extTwo, QED.Integration.TwoLoop.classLXMomenta,
      QED.Integration.TwoLoop.classCpSpMomenta, QED.Integration.TwoLoop.classCmSmMomenta]

theorem inflowZ_rowTwo : ∀ s j l v r, inflowZ (seTwoF s j l)
    (fun f => class5LoopMatrix (innerRep s j) (idxTwo f) r) v = 0 := by decide +kernel

theorem inflowZ_extTwo : ∀ s j l v r, inflowZ (seTwoF s j l)
    (fun f => extTwo j (idxTwo f) r) v + extZ (seTwoF s j l) v r = 0 := by decide +kernel

theorem loopCount_seTwoF : ∀ s j l, loopCount (seTwoF s j l) = 2 := by
  simp only [loopCount_eq_card]
  decide +kernel

theorem det_rowTwo_aux : ∀ s j l, ∀ f g : Line (seTwoF s j l),
    ¬ (IsChord f ∧ IsChord g ∧ f.label ≠ g.label) ∨
    IsUnit (class5LoopMatrix (innerRep s j) (idxTwo f) 0 *
        class5LoopMatrix (innerRep s j) (idxTwo g) 1 -
      class5LoopMatrix (innerRep s j) (idxTwo f) 1 *
        class5LoopMatrix (innerRep s j) (idxTwo g) 0) := by
  simp only [Int.isUnit_iff]
  intro s j l
  fin_cases s <;> fin_cases j <;> fin_cases l <;> decide +kernel

theorem det_rowTwo (s : Fin 2) (j : Fin 3) (l : Fin 4) (e : Fin 2 → Line (seTwoF s j l))
    (he : Function.Injective e) (hc : ∀ r, IsChord (e r)) :
    IsUnit (Matrix.of fun r t => class5LoopMatrix (innerRep s j) (idxTwo (e r)) t).det := by
  rw [Matrix.det_fin_two]
  refine (det_rowTwo_aux s j l (e 0) (e 1)).resolve_left (not_not.2 ⟨hc 0, hc 1, fun h => ?_⟩)
  have h01 : (0 : Fin 2) = 1 := he (QED.TwoLoop.Chord.label_injective h)
  exact absurd h01 (by decide)

/-- **The value of `seTwoF` in the routing of the two-loop class.** -/
theorem value_seTwoF (Q : Params) (s : Fin 2) (j : Fin 3) (l : Fin 4) (p' p : Fin 4 → ℝ)
    (αOut βIn μ : Fin 1 → Fin 4) :
    contractionValue₂ Q (seTwoF s j l) (fun _ => p') (fun _ => p) (fun _ => p' - p) αOut βIn μ =
      QED.TwoLoop.jointEnergyFirstIntegral 2 fun ℓ => (((2 * Real.pi) ^ (4 * 2) : ℝ) : ℂ)⁻¹ *
        regulatedAmplitude₂ Q (seTwoF s j l) (fun _ => p) (fun _ => p' - p)
          (fun f => lineMomentum (castLoopMatrix (class5LoopMatrix (innerRep s j)))
            (extMomenta (innerRep s j) p p') (idxTwo f) ℓ) αOut βIn μ := by
  have h : ∀ ℓ : Fin 2 → Fin 4 → ℝ,
      rowMom (fun f : Line (seTwoF s j l) => class5LoopMatrix (innerRep s j) (idxTwo f))
        (fun f => extTwo j (idxTwo f)) p p' ℓ =
      fun f => lineMomentum (castLoopMatrix (class5LoopMatrix (innerRep s j)))
        (extMomenta (innerRep s j) p p') (idxTwo f) ℓ := by
    intro ℓ
    funext f ν
    rw [rowMom, ← extMomenta_innerRep s j p p']
    simp [QED.Integration.TwoLoop.lineMomentum, castLoopMatrix]
  rw [contractionValue₂_eq_of_rows Q (loopCount_seTwoF s j l) (inflowZ_rowTwo s j l)
    (inflowZ_extTwo s j l) (det_rowTwo s j l)]
  simp only [h]

/-! ### The lines -/

/-- The five fermion lines, from `i` to `i + 1`. -/
def lineTwo (s : Fin 2) (j : Fin 3) (l : Fin 4) (i : Fin 5) : FermionLine (seTwoF s j l) :=
  ⟨⟨i.succ, seKF_ne l _⟩, by revert s j l i; decide +kernel⟩

/-- The two photon lines. -/
def photTwo (s : Fin 2) (j : Fin 3) (l : Fin 4) (c : Fin 2) : PhotonLine (seTwoF s j l) :=
  ⟨seSlotF l (sePos2 j (seChord2 s c).1), by revert s j l c; decide +kernel⟩

theorem lineTwo_bijective : ∀ s j l, Function.Bijective (lineTwo s j l) := by decide +kernel

theorem photTwo_bijective : ∀ s j l, Function.Bijective (photTwo s j l) := by decide +kernel

theorem lineTwo_tail : ∀ s j l i, (lineTwo s j l i).tail.1 = i.castSucc := by decide +kernel

theorem photTwo_head : ∀ s j l c, (photTwo s j l c).head =
    seSlotF l (sePos2 j (seChord2 s c).2) := by decide +kernel

theorem out_seTwoF : ∀ s j l (t : Wick.FermionVertex (seKF l)),
    (seTwoF s j l).1.1 (.inl 0) = .inr t ↔ t.1 = Fin.last 5 := by decide +kernel

theorem in_seTwoF : ∀ s j l (t : Wick.FermionVertex (seKF l)),
    (seTwoF s j l).1.1 (.inr t) = .inl 0 ↔ t.1 = 0 := by decide +kernel

theorem ext_seTwoF : ∀ s j l (a : Wick.PhotonSlot (seKF l)),
    (seTwoF s j l).1.2 (.inl 0) = .inr a ↔ a = seSlotF l (seExt2 j) := by decide +kernel

theorem slotF_bijective : ∀ l, Function.Bijective (seSlotF l) := by decide +kernel

theorem cycle_seTwoF : ∀ s j l x, Equiv.Perm.SameCycle (seTwoF s j l).1.1 x (.inl 0) := by
  decide +kernel

/-- The external photon and the ends of the two photon lines, on the five gauge vertices. -/
def piTwoFun (s : Fin 2) (j : Fin 3) : Fin 5 → Fin 5 :=
  ![seExt2 j, sePos2 j (seChord2 s 0).1, sePos2 j (seChord2 s 0).2, sePos2 j (seChord2 s 1).1,
    sePos2 j (seChord2 s 1).2]

theorem piTwoFun_bijective : ∀ s j, Function.Bijective (piTwoFun s j) := by decide

/-- `piTwoFun` as a permutation. -/
noncomputable def piTwo (s : Fin 2) (j : Fin 3) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective _ (piTwoFun_bijective s j)

/-! ### The chain -/

section Chain

open QED.TwoLoop.LimitCovariance (openChain chainNum kron pvEta)
open QED.TwoLoop.Insertion (fermionCtMatrix electronInsertion zeroFlavoring)
open QED.TwoLoop.Bridge (propDenom)

theorem vMat_gauge {n : ℕ} {κ : Fin (n + 1) → Wick.VertexKind} (Q : Params)
    (lor : Wick.PhotonSlot κ → Fin 4) (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (t : Fin (n + 1))
    (h : κ t = .gauge) (h0 : 0 < (κ t).photonSlots) :
    vMat Q κ lor kψ t = (I * Q.e) • Dirac.gamma (lor ⟨t, ⟨0, h0⟩⟩) := by
  ext a b
  simp only [vMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  unfold Wick.vertexFactor
  split
  · rfl
  all_goals rename_i h'; rw [h] at h'; cases h'

theorem vMat_fermionCt {n : ℕ} {κ : Fin (n + 1) → Wick.VertexKind} (Q : Params)
    (lor : Wick.PhotonSlot κ → Fin 4) (kψ : Wick.FermionVertex κ → Fin 4 → ℝ) (t : Fin (n + 1))
    (h : κ t = .fermionCt) (h0 : κ t ≠ .photonCt) :
    vMat Q κ lor kψ t = (-I) • fermionCtMatrix Q.δ₂ Q.δm Q.m (kψ ⟨t, h0⟩) := by
  ext a b
  simp only [vMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  unfold Wick.vertexFactor
  split
  case h_3 => rfl
  all_goals rename_i h'; rw [h] at h'; cases h'

/-- The chain of six vertices with an insertion on line `l` is the chain of five vertices. -/
theorem lineProd_insert (l : Fin 4) (a : ℂ) (G : Fin 6 → Matrix (Fin 4) (Fin 4) ℂ)
    (g : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (E : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ)
    (F : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (hG : ∀ i, G ((seIns l).succAbove i) = a • g i)
    (hE : ∀ i, E i = F (l.predAbove i)) :
    lineProd 5 G E =
      a ^ 5 • openChain g (fun i => if i = l then F l * G (seIns l) * F l else F i) := by
  have h0 := hG 0; have h1 := hG 1; have h2 := hG 2; have h3 := hG 3; have h4 := hG 4
  have e0 := hE 0; have e1 := hE 1; have e2 := hE 2; have e3 := hE 3; have e4 := hE 4
  simp only [lineProd, openChain]
  fin_cases l
  · change G 0 = _ at h0; change G 2 = _ at h1; change G 3 = _ at h2; change G 4 = _ at h3
    change G 5 = _ at h4; change E 0 = F 0 at e0; change E 1 = F 0 at e1
    change E 2 = F 1 at e2; change E 3 = F 2 at e3; change E 4 = F 3 at e4
    change G 5 * E 4 * G 4 * E 3 * G 3 * E 2 * G 2 * E 1 * G 1 * E 0 * G 0 =
      a ^ 5 • (g 4 * F 3 * g 3 * F 2 * g 2 * F 1 * g 1 * (F 0 * G 1 * F 0) * g 0)
    simp only [h0, h1, h2, h3, h4, e0, e1, e2, e3, e4, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    congr 1; ring
  · change G 0 = _ at h0; change G 1 = _ at h1; change G 3 = _ at h2; change G 4 = _ at h3
    change G 5 = _ at h4; change E 0 = F 0 at e0; change E 1 = F 1 at e1
    change E 2 = F 1 at e2; change E 3 = F 2 at e3; change E 4 = F 3 at e4
    change G 5 * E 4 * G 4 * E 3 * G 3 * E 2 * G 2 * E 1 * G 1 * E 0 * G 0 =
      a ^ 5 • (g 4 * F 3 * g 3 * F 2 * g 2 * (F 1 * G 2 * F 1) * g 1 * F 0 * g 0)
    simp only [h0, h1, h2, h3, h4, e0, e1, e2, e3, e4, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    congr 1; ring
  · change G 0 = _ at h0; change G 1 = _ at h1; change G 2 = _ at h2; change G 4 = _ at h3
    change G 5 = _ at h4; change E 0 = F 0 at e0; change E 1 = F 1 at e1
    change E 2 = F 2 at e2; change E 3 = F 2 at e3; change E 4 = F 3 at e4
    change G 5 * E 4 * G 4 * E 3 * G 3 * E 2 * G 2 * E 1 * G 1 * E 0 * G 0 =
      a ^ 5 • (g 4 * F 3 * g 3 * (F 2 * G 3 * F 2) * g 2 * F 1 * g 1 * F 0 * g 0)
    simp only [h0, h1, h2, h3, h4, e0, e1, e2, e3, e4, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    congr 1; ring
  · change G 0 = _ at h0; change G 1 = _ at h1; change G 2 = _ at h2; change G 3 = _ at h3
    change G 5 = _ at h4; change E 0 = F 0 at e0; change E 1 = F 1 at e1
    change E 2 = F 2 at e2; change E 3 = F 3 at e3; change E 4 = F 3 at e4
    change G 5 * E 4 * G 4 * E 3 * G 3 * E 2 * G 2 * E 1 * G 1 * E 0 * G 0 =
      a ^ 5 • (g 4 * (F 3 * G 4 * F 3) * g 3 * F 2 * g 2 * F 1 * g 1 * F 0 * g 0)
    simp only [h0, h1, h2, h3, h4, e0, e1, e2, e3, e4, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
    congr 1; ring

theorem openChain_smul (g : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ) (c : Fin 4 → ℂ)
    (F : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
    openChain g (fun i => c i • F i) = (∏ i, c i) • openChain g F := by
  simp only [openChain, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.prod_univ_four]
  congr 1
  ring

theorem psiMomentum₂_line {N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction 1 1 κ}
    (pIn : Fin 1 → Fin 4 → ℝ) (k : Line C → Fin 4 → ℝ) (f : FermionLine C) :
    psiMomentum₂ C pIn k f.1 = k (.inl f) := by
  unfold psiMomentum₂
  split
  · rename_i j hj
    have := f.2
    simp [hj] at this
  · rfl

/-- The two denominators of a photon line. -/
noncomputable def photDen (Q : Params) (k : Fin 4 → ℝ) : ℂ :=
  (propDenom Q.mγ Q.ε k)⁻¹ * (propDenom Q.Λ Q.ε k)⁻¹

/-- **The amplitude of `seTwoF`** at line momenta equal to `q (l.predAbove i)` on the line `i`. -/
theorem regulatedAmplitude₂_seTwoF (Q : Params) (hε : Q.ε ≠ 0) (s : Fin 2) (j : Fin 3) (l : Fin 4)
    (pIn kIn : Fin 1 → Fin 4 → ℝ) (k : Line (seTwoF s j l) → Fin 4 → ℝ) (q : Fin 4 → Fin 4 → ℝ)
    (hq : ∀ i, k (.inl (lineTwo s j l i)) = q (l.predAbove i)) (αOut βIn μ : Fin 1 → Fin 4) :
    regulatedAmplitude₂ Q (seTwoF s j l) pIn kIn k αOut βIn μ =
      (I * Q.e) ^ 5 * (1 / I) ^ 4 *
        (photDen Q (k (.inr (photTwo s j l 0))) * photDen Q (k (.inr (photTwo s j l 1)))) *
        chainNum Q (piTwo s j) (fun i => if i = l then electronInsertion Q.m Q.ε Q.δ₂ Q.δm (q l)
          else QED.OneLoop.electronPropagator Q.m Q.ε (q i)) (μ 0) (αOut 0) (βIn 0) := by
  classical
  rw [QED.TwoLoop.Insertion.regulatedAmplitude₂_eq_zeroFlavoring Q (cycle_seTwoF s j l),
    contractionAmplitude₂_openLine Q (seTwoF s j l) (seKF_ne l) (lineTwo s j l)
      (lineTwo_bijective s j l) (fun _ => rfl) (lineTwo_tail s j l) (out_seTwoF s j l)
      (in_seTwoF s j l)]
  let e := Equiv.ofBijective _ (slotF_bijective l)
  rw [← (Equiv.arrowCongr e (Equiv.refl (Fin 4))).sum_comp]
  simp only [chainNum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  set lor : Wick.PhotonSlot (seKF l) → Fin 4 :=
    (Equiv.arrowCongr e (Equiv.refl (Fin 4))) L with hlor
  have hL : ∀ i, lor (seSlotF l i) = L i := fun i => by
    change L (e.symm (e i)) = L i
    rw [e.symm_apply_apply]
  have h1 : (if ∀ a, (seTwoF s j l).1.2 (.inl 0) = .inr a → lor a = μ 0 then (1 : ℂ) else 0) =
      kron (μ 0) (L (piTwo s j 0)) := by
    simp only [ext_seTwoF, forall_eq, hL]
    rfl
  have h2 : (∏ g : PhotonLine (seTwoF s j l), (1 / I) *
      QED.OneLoop.photonPropagator Q.mγ Q.Λ Q.ε (k (.inr g)) (lor g.1) (lor g.head)) =
      (photDen Q (k (.inr (photTwo s j l 0))) * photDen Q (k (.inr (photTwo s j l 1)))) *
        (pvEta Q (L (piTwo s j 1)) (L (piTwo s j 2)) *
          pvEta Q (L (piTwo s j 3)) (L (piTwo s j 4))) := by
    rw [← (Equiv.ofBijective _ (photTwo_bijective s j l)).prod_comp, Fin.prod_univ_two]
    simp only [Equiv.ofBijective_apply, photTwo_head,
      QED.TwoLoop.Bridge.photonPropagator_eq_mul _ _ hε]
    simp only [photTwo, hL]
    unfold pvEta photDen
    change (1 / I * (((Minkowski.metric (L (piTwo s j 1)) (L (piTwo s j 2)) * _ : ℝ) : ℂ) * _)) *
      (1 / I * (((Minkowski.metric (L (piTwo s j 3)) (L (piTwo s j 4)) * _ : ℝ) : ℂ) * _)) = _
    ring
  have hct : seKF l (seIns l) = .fermionCt := by simp [seKF]
  have hg : ∀ i, seKF l ((seIns l).succAbove i) = .gauge := fun i => by
    simp [seKF, Fin.succAbove_ne]
  have hψ : psiMomentum₂ (seTwoF s j l) pIn k ⟨seIns l, seKF_ne l _⟩ = q l := by
    have h := psiMomentum₂_line pIn k (lineTwo s j l l.castSucc)
    rw [hq, Fin.predAbove_castSucc_self] at h
    exact h
  have h3 := lineProd_insert l (I * Q.e) (vMat Q (seKF l) lor (psiMomentum₂ (seTwoF s j l) pIn k))
    (fun t => Dirac.gamma (L t))
    (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (k (.inl (lineTwo s j l i))))
    (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (q i))
    (fun i => by
      rw [vMat_gauge Q lor _ _ (hg i) (seKF_slots l i)]
      exact congrArg _ (congrArg _ (hL i)))
    (fun i => by rw [hq])
  have h4 : (fun i => if i = l then ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (q l)) *
        vMat Q (seKF l) lor (psiMomentum₂ (seTwoF s j l) pIn k) (seIns l) *
          ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (q l))
      else (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (q i)) =
      fun i => (1 / I) • (if i = l then electronInsertion Q.m Q.ε Q.δ₂ Q.δm (q l)
          else QED.OneLoop.electronPropagator Q.m Q.ε (q i)) := by
    funext i
    split_ifs
    · rw [vMat_fermionCt Q lor _ _ hct (seKF_ne l _), hψ, electronInsertion]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_neg, ← neg_smul]
      congr 1
      field_simp
    · rfl
  rw [h1, h2, h3, h4, openChain_smul (fun t => Dirac.gamma (L t)) (fun _ => 1 / I)]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end Chain

end QED.ChainProof.SetECtLine

end
