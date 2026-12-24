/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetECtLineTwo

/-!
# The one-loop graphs with two `fermionCt`: the integrand

`value_seOneFF`: the value of `seOneFF m` is the energy-first integral of the vertex chain of
`segOut`, `segIn`: the electron propagators on the two sides of the external photon, with the
insertions `X = δ₂ k̸ + δ_m m` between them.
-/

@[expose] public section

open Complex Matrix
open QED.WickModel QED.TwoLoop.Enumeration

namespace QED.ChainProof.SetECtLine

open QED.ChainProof.SetEEnum QED.ChainProof.SetCPauli
open QED.TwoLoop.Insertion (vertexChain fermionCtMatrix)

/-- The four fermion lines, from `i` to `i + 1`. -/
def lineOne (m : Fin 3) (i : Fin 4) : FermionLine (seOneFF m) :=
  ⟨⟨i.succ, seKFF_ne m _⟩, by revert m i; decide +kernel⟩

/-- The photon line. -/
def photOne (m : Fin 3) (_ : Fin 1) : PhotonLine (seOneFF m) :=
  ⟨seSlotFF m 0, by revert m; decide +kernel⟩

/-- The coefficient of the loop momentum. -/
def rowOne {m : Fin 3} (f : Line (seOneFF m)) (_ : Fin 1) : ℤ :=
  match f with
  | .inl _ => 1
  | .inr _ => -1

/-- The coefficients of `p`, `p'`. -/
def extOne {m : Fin 3} (f : Line (seOneFF m)) : Fin 2 → ℤ :=
  match f with
  | .inl f => if f.1.1.1 ≤ (sePosFF m 1).1 then ![1, 0] else ![0, 1]
  | .inr _ => ![0, 0]

theorem lineOne_bijective : ∀ m, Function.Bijective (lineOne m) := by decide +kernel

theorem photOne_bijective : ∀ m, Function.Bijective (photOne m) := by decide +kernel

theorem lineOne_tail : ∀ m i, (lineOne m i).tail.1 = i.castSucc := by decide +kernel

theorem photOne_head : ∀ m c, (photOne m c).head = seSlotFF m 2 := by decide +kernel

theorem out_seOneFF : ∀ m (t : Wick.FermionVertex (seKFF m)),
    (seOneFF m).1.1 (.inl 0) = .inr t ↔ t.1 = Fin.last 4 := by decide +kernel

theorem in_seOneFF : ∀ m (t : Wick.FermionVertex (seKFF m)),
    (seOneFF m).1.1 (.inr t) = .inl 0 ↔ t.1 = 0 := by decide +kernel

theorem ext_seOneFF : ∀ m (a : Wick.PhotonSlot (seKFF m)),
    (seOneFF m).1.2 (.inl 0) = .inr a ↔ a = seSlotFF m 1 := by decide +kernel

theorem slotFF_bijective : ∀ m, Function.Bijective (seSlotFF m) := by decide +kernel

theorem cycle_seOneFF : ∀ m x, Equiv.Perm.SameCycle (seOneFF m).1.1 x (.inl 0) := by
  decide +kernel

theorem loopCount_seOneFF : ∀ m, loopCount (seOneFF m) = 1 := by
  simp only [loopCount_eq_card]
  decide +kernel

theorem inflowZ_rowOne : ∀ m v r, inflowZ (seOneFF m) (fun f => rowOne f r) v = 0 := by
  decide +kernel

theorem inflowZ_extOne : ∀ m v r,
    inflowZ (seOneFF m) (fun f => extOne f r) v + extZ (seOneFF m) v r = 0 := by decide +kernel

theorem det_rowOne (m : Fin 3) (e : Fin 1 → Line (seOneFF m)) (_ : Function.Injective e)
    (_ : ∀ r, IsChord (e r)) : IsUnit (Matrix.of fun r t => rowOne (e r) t).det := by
  rw [Matrix.det_fin_one, Matrix.of_apply, Int.isUnit_iff]
  rcases e 0 with _ | _
  · exact .inl rfl
  · exact .inr rfl

/-! ### The amplitude -/

/-- An electron line with `n` insertions of `X = δ₂ k̸ + δ_m m`: `S̃ X S̃ ⋯ X S̃`. -/
noncomputable def seg (Q : Params) (k : Fin 4 → ℝ) : ℕ → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => QED.OneLoop.electronPropagator Q.m Q.ε k
  | n + 1 => seg Q k n * fermionCtMatrix Q.δ₂ Q.δm Q.m k *
      QED.OneLoop.electronPropagator Q.m Q.ε k

/-- The numbers of insertions on the incoming side of the external photon. -/
def nIn : Fin 3 → ℕ := ![2, 1, 0]

/-- The numbers of insertions on the outgoing side of the external photon. -/
def nOut : Fin 3 → ℕ := ![0, 1, 2]

theorem photonPropagator_neg' (mγ Λ ε : ℝ) (k : Fin 4 → ℝ) (ν ρ : Fin 4) :
    QED.OneLoop.photonPropagator mγ Λ ε (-k) ν ρ = QED.OneLoop.photonPropagator mγ Λ ε k ν ρ := by
  simp [QED.OneLoop.photonPropagator, Minkowski.dot]

theorem sum_fin3 (f : (Fin 3 → Fin 4) → ℂ) : ∑ L, f L = ∑ ν, ∑ y, ∑ ρ, f ![ν, y, ρ] := by
  rw [← (Fin.consEquiv (fun _ : Fin 3 => Fin 4)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin 2 => Fin 4)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
  refine Finset.sum_congr rfl fun ρ _ => congrArg f (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The momentum of the line `i`: `q` before the external photon, `q'` after it. -/
def momOne (m : Fin 3) (q q' : Fin 4 → ℝ) (i : Fin 4) : Fin 4 → ℝ :=
  if i.1 < (sePosFF m 1).1 then q else q'

theorem seKFF_pos : ∀ m i, seKFF m (sePosFF m i) = .gauge := by decide

/-- The spinor chain of `seOneFF m`. -/
theorem lineProd_seOneFF (Q : Params) (m : Fin 3) (lor : Wick.PhotonSlot (seKFF m) → Fin 4)
    (kψ : Wick.FermionVertex (seKFF m) → Fin 4 → ℝ) (q q' : Fin 4 → ℝ) (ν y ρ : Fin 4)
    (h0 : lor (seSlotFF m 0) = ν) (h1 : lor (seSlotFF m 1) = y) (h2 : lor (seSlotFF m 2) = ρ)
    (hk : ∀ i : Fin 4, kψ ⟨i.succ, seKFF_ne m _⟩ = momOne m q q' i) :
    lineProd 4 (vMat Q (seKFF m) lor kψ)
        (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (momOne m q q' i)) =
      ((I * Q.e) ^ 3 * (1 / I) ^ 2) • (Dirac.gamma ρ * seg Q q' (nOut m) * Dirac.gamma y *
        seg Q q (nIn m) * Dirac.gamma ν) := by
  have hg : ∀ i, vMat Q (seKFF m) lor kψ (sePosFF m i) =
      (I * Q.e) • Dirac.gamma (lor (seSlotFF m i)) := fun i =>
    vMat_gauge Q lor kψ _ (seKFF_pos m i) (seKFF_slots m i)
  have hc : ∀ i : Fin 4, seKFF m i.succ = .fermionCt → vMat Q (seKFF m) lor kψ i.succ =
      (-I) • fermionCtMatrix Q.δ₂ Q.δm Q.m (momOne m q q' i) := fun i h => by
    rw [vMat_fermionCt Q lor kψ _ h (seKFF_ne m _), hk]
  have g0 := hg 0; have g1 := hg 1; have g2 := hg 2
  rw [h0] at g0; rw [h1] at g1; rw [h2] at g2
  have hI : I ≠ 0 := I_ne_zero
  have hI2 : I ^ 2 = -1 := I_sq
  simp only [lineProd]
  fin_cases m
  · have c0 := hc 0 rfl; have c1 := hc 1 rfl
    change vMat Q _ lor kψ 4 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q') *
      vMat Q _ lor kψ 3 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q) *
      vMat Q _ lor kψ 2 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q) *
      vMat Q _ lor kψ 1 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q) *
      vMat Q _ lor kψ 0 = _
    change vMat Q _ lor kψ 0 = _ at g0; change vMat Q _ lor kψ 3 = _ at g1
    change vMat Q _ lor kψ 4 = _ at g2
    change vMat Q _ lor kψ 1 = (-I) • fermionCtMatrix Q.δ₂ Q.δm Q.m q at c0
    change vMat Q _ lor kψ 2 = (-I) • fermionCtMatrix Q.δ₂ Q.δm Q.m q at c1
    rw [g0, g1, g2, c0, c1]
    change _ = _ • (_ * seg Q q' 0 * _ * seg Q q 2 * _)
    simp only [seg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    field_simp
  · have c0 := hc 0 rfl; have c1 := hc 2 rfl
    change vMat Q _ lor kψ 4 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q') *
      vMat Q _ lor kψ 3 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q') *
      vMat Q _ lor kψ 2 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q) *
      vMat Q _ lor kψ 1 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q) *
      vMat Q _ lor kψ 0 = _
    change vMat Q _ lor kψ 0 = _ at g0; change vMat Q _ lor kψ 2 = _ at g1
    change vMat Q _ lor kψ 4 = _ at g2
    change vMat Q _ lor kψ 1 = (-I) • fermionCtMatrix Q.δ₂ Q.δm Q.m q at c0
    change vMat Q _ lor kψ 3 = (-I) • fermionCtMatrix Q.δ₂ Q.δm Q.m q' at c1
    rw [g0, g1, g2, c0, c1]
    change _ = _ • (_ * seg Q q' 1 * _ * seg Q q 1 * _)
    simp only [seg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    field_simp
  · have c0 := hc 1 rfl; have c1 := hc 2 rfl
    change vMat Q _ lor kψ 4 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q') *
      vMat Q _ lor kψ 3 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q') *
      vMat Q _ lor kψ 2 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q') *
      vMat Q _ lor kψ 1 * ((1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε q) *
      vMat Q _ lor kψ 0 = _
    change vMat Q _ lor kψ 0 = _ at g0; change vMat Q _ lor kψ 1 = _ at g1
    change vMat Q _ lor kψ 4 = _ at g2
    change vMat Q _ lor kψ 2 = (-I) • fermionCtMatrix Q.δ₂ Q.δm Q.m q' at c0
    change vMat Q _ lor kψ 3 = (-I) • fermionCtMatrix Q.δ₂ Q.δm Q.m q' at c1
    rw [g0, g1, g2, c0, c1]
    change _ = _ • (_ * seg Q q' 2 * _ * seg Q q 0 * _)
    simp only [seg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    field_simp

/-- **The amplitude of `seOneFF`.** -/
theorem regulatedAmplitude₂_seOneFF (Q : Params) (m : Fin 3) (pIn kIn : Fin 1 → Fin 4 → ℝ)
    (k : Line (seOneFF m) → Fin 4 → ℝ) (q q' r : Fin 4 → ℝ)
    (hk : ∀ i, k (.inl (lineOne m i)) = momOne m q q' i) (hr : k (.inr (photOne m 0)) = -r)
    (αOut βIn μ : Fin 1 → Fin 4) :
    (((2 * Real.pi) ^ (4 * 1) : ℝ) : ℂ)⁻¹ *
        regulatedAmplitude₂ Q (seOneFF m) pIn kIn k αOut βIn μ =
      vertexChain Q.e (μ 0) (seg Q q' (nOut m)) (seg Q q (nIn m))
        (QED.OneLoop.photonPropagator Q.mγ Q.Λ Q.ε r) (αOut 0) (βIn 0) := by
  classical
  rw [QED.TwoLoop.Insertion.regulatedAmplitude₂_eq_zeroFlavoring Q (cycle_seOneFF m),
    contractionAmplitude₂_openLine Q (seOneFF m) (seKFF_ne m) (lineOne m)
      (lineOne_bijective m) (fun _ => rfl) (lineOne_tail m) (out_seOneFF m) (in_seOneFF m)]
  let e := Equiv.ofBijective _ (slotFF_bijective m)
  rw [← (Equiv.arrowCongr e (Equiv.refl (Fin 4))).sum_comp, sum_fin3]
  have hterm : ∀ ν y ρ : Fin 4,
      (if ∀ a, (seOneFF m).1.2 (.inl 0) = .inr a →
          (Equiv.arrowCongr e (Equiv.refl (Fin 4))) ![ν, y, ρ] a = μ 0 then (1 : ℂ) else 0) *
          (∏ g : PhotonLine (seOneFF m), (1 / I) * QED.OneLoop.photonPropagator Q.mγ Q.Λ Q.ε
            (k (.inr g)) ((Equiv.arrowCongr e (Equiv.refl (Fin 4))) ![ν, y, ρ] g.1)
              ((Equiv.arrowCongr e (Equiv.refl (Fin 4))) ![ν, y, ρ] g.head)) *
          lineProd 4 (vMat Q (seKFF m) ((Equiv.arrowCongr e (Equiv.refl (Fin 4))) ![ν, y, ρ])
            (psiMomentum₂ (seOneFF m) pIn k))
            (fun i => (1 / I) • QED.OneLoop.electronPropagator Q.m Q.ε (k (.inl (lineOne m i))))
            (αOut 0) (βIn 0) =
        if y = μ 0 then (1 / I) * QED.OneLoop.photonPropagator Q.mγ Q.Λ Q.ε r ν ρ *
          (((I * Q.e) ^ 3 * (1 / I) ^ 2) * (Dirac.gamma ρ * seg Q q' (nOut m) * Dirac.gamma y *
            seg Q q (nIn m) * Dirac.gamma ν) (αOut 0) (βIn 0)) else 0 := by
    intro ν y ρ
    set lor : Wick.PhotonSlot (seKFF m) → Fin 4 :=
      (Equiv.arrowCongr e (Equiv.refl (Fin 4))) ![ν, y, ρ] with hlor
    have hL : ∀ i, lor (seSlotFF m i) = ![ν, y, ρ] i := fun i => by
      change ![ν, y, ρ] (e.symm (e i)) = _
      rw [e.symm_apply_apply]
    have h1 := lineProd_seOneFF Q m lor (psiMomentum₂ (seOneFF m) pIn k) q q' ν y ρ (hL 0) (hL 1)
      (hL 2) (fun i => (psiMomentum₂_line pIn k (lineOne m i)).trans (hk i))
    simp only [hk, h1]
    rw [← (Equiv.ofBijective _ (photOne_bijective m)).prod_comp, Fin.prod_univ_one]
    simp only [Equiv.ofBijective_apply, photOne_head, hr, photonPropagator_neg', ext_seOneFF,
      forall_eq, hL]
    change (if y = μ 0 then (1 : ℂ) else 0) * ((1 / I) *
      QED.OneLoop.photonPropagator Q.mγ Q.Λ Q.ε r (lor (seSlotFF m 0)) ρ) * _ = _
    rw [hL 0]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_zero, ite_mul, one_mul, zero_mul]
  simp only [hterm]
  unfold vertexChain
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (μ 0), ite_eq_left (Finset.mem_univ _)]
  rw [mul_one]
  ring

/-- **The value of `seOneFF`.** -/
theorem value_seOneFF (Q : Params) (m : Fin 3) (p' p : Fin 4 → ℝ) (αOut βIn μ : Fin 1 → Fin 4) :
    contractionValue₂ Q (seOneFF m) (fun _ => p') (fun _ => p) (fun _ => p' - p) αOut βIn μ =
      QED.TwoLoop.jointEnergyFirstIntegral 1 fun ℓ =>
        vertexChain Q.e (μ 0) (seg Q (p' + ℓ 0) (nOut m)) (seg Q (p + ℓ 0) (nIn m))
          (QED.OneLoop.photonPropagator Q.mγ Q.Λ Q.ε (ℓ 0)) (αOut 0) (βIn 0) := by
  rw [contractionValue₂_eq_of_rows Q (loopCount_seOneFF m) (inflowZ_rowOne m) (inflowZ_extOne m)
    (det_rowOne m)]
  congr 1
  funext ℓ
  refine regulatedAmplitude₂_seOneFF Q m _ _ _ (p + ℓ 0) (p' + ℓ 0) (ℓ 0) (fun i => ?_) ?_ _ _ _
  · have hi : (lineOne m i).1.1.1 = i.1 + 1 := rfl
    simp only [rowMom, rowOne, extOne, momOne, hi, Fin.sum_univ_one, one_smul, Nat.succ_le_iff]
    split_ifs <;> simp [add_comm]
  · simp [rowMom, rowOne, extOne]

end QED.ChainProof.SetECtLine

end
