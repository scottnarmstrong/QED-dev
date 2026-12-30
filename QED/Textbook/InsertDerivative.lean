/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertAmplitude
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# The derivative over a fermion cycle or the open paths
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel QED.Graded QED.PowerCounting
open QED.PowerCounting.Frame QED.Dirac QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV Matrix
open scoped Classical Matrix.Norms.Operator

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (g : Grading κ) (φ : Flavoring F κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (p : Fin nf → Vec) (q : Fin na → Vec) (w : Line C → CVec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)

private theorem hasDerivAt_entry {f : ℝ → Mat} {A : Mat} (h : HasDerivAt f A 0)
    (i j : Fin 4) : HasDerivAt (fun s => f s i j) (A i j) 0 := by
  let L : Mat →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

private theorem replace_product {X : Type} [Fintype X] (u v : X → ℂ) (i : X) :
    (∏ j, if i = j then v j else u j) = v i * ∏ j ∈ Finset.univ.erase i, u j := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if i = j then v j else u j)
    (Finset.mem_univ i)]
  simp only [ite_true]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  exact ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)

private theorem finite_product_probe {X : Type} [Fintype X] (s : X → Prop)
    (u : X → ℝ → ℂ) (v : X → ℂ) (c : ℂ)
    (h : ∀ i, HasDerivAt (u i) (if s i then c * v i else 0) 0) :
    HasDerivAt (fun t : ℝ => ∏ i, u i t)
      (c * ∑ i ∈ Finset.univ.filter s, ∏ j, if i = j then v j else u j 0) 0 := by
  classical
  have hh := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i _ => h i)
  convert hh using 1
  simp only [Finset.sum_filter, Finset.mul_sum, replace_product, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private def factor : Mark C → ℂ
  | .inl f => electron Φ (φ f.1) (w (.inl f)) (β f.1) (α f.tail)
  | .inr t => spinEntry P Φ D g φ α β lor t (psiComplex C p w t)

private def replacement (ν : Fin 4) : Mark C → ℂ
  | .inl f => (electron Φ (φ f.1) (w (.inl f)) * probeVertex P ν *
      electron Φ (φ f.1) (w (.inl f))) (β f.1) (α f.tail)
  | .inr t => contactEntry P D g φ α β t ν

private def onMark (z : Option (ClosedLoop C)) : Mark C → Prop
  | .inl f => onPath C z f.1
  | .inr t => onPath C z t

private def photonWeight : ℂ :=
  matchLegs α β lor a b μ C *
    (lightBoundary P Φ D g α β lor q C *
      ∏ u : PhotonLine C, lifted P Φ D g α β lor (.inr u : Line C) (w (.inr u)) *
        dProdC 0 [P.mγ, P.Λ] (w (.inr u)))

variable [Fintype F]

private theorem marked_network (ν : Fin 4) (m : Option (Mark C)) :
    markedAmplitude P Φ D C g p q a b μ w ν m =
      ∑ φ ∈ Finset.univ.filter (Preserves Φ C), (loopWeight Φ C φ : ℂ) *
        ∑ α, ∑ β, ∑ lor,
          photonWeight P Φ D g α β lor q w a b μ *
            ∏ j, if m = some j then replacement P Φ D g φ α β w ν j
              else factor P Φ D g φ α β lor p w j := by
  unfold markedAmplitude
  refine Finset.sum_congr rfl fun φ _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [factor, replacement, photonWeight]
  have hprod : (∏ f : FermionLine C,
      (if m = some (.inl f) then electron Φ (φ f.1) (w (.inl f)) * probeVertex P ν *
        electron Φ (φ f.1) (w (.inl f)) else electron Φ (φ f.1) (w (.inl f)))
          (β f.1) (α f.tail)) =
      ∏ f : FermionLine C, if m = some (.inl f) then
        (electron Φ (φ f.1) (w (.inl f)) * probeVertex P ν *
          electron Φ (φ f.1) (w (.inl f))) (β f.1) (α f.tail)
        else electron Φ (φ f.1) (w (.inl f)) (β f.1) (α f.tail) := by
    refine Finset.prod_congr rfl fun f _ => ?_
    split_ifs <;> rfl
  rw [hprod]
  ring

private theorem all_insertions (ν : Fin 4) (z : Option (ClosedLoop C)) :
    lineInsertions P Φ D C g p q a b μ w ν z +
      contactInsertions P Φ D C g p q a b μ w ν z =
    ∑ j ∈ Finset.univ.filter (onMark (C := C) z),
      markedAmplitude P Φ D C g p q a b μ w ν (some j) := by
  simp only [lineInsertions, contactInsertions, Finset.sum_filter]
  rw [Fintype.sum_sum_type]
  rfl

private def pathShift (z : Option (ClosedLoop C)) (ν : Fin 4) (lam : ℂ)
    (s : ℝ) (i : Line C) : CVec :=
  w i + match i with
    | .inl f => if onPath C z f.1 then s • (lam • cv (direction ν)) else 0
    | .inr _ => 0

private theorem pathShift_zero (z : Option (ClosedLoop C)) (ν : Fin 4) (lam : ℂ) :
    pathShift w z ν lam 0 = w := by
  funext i
  cases i with
  | inl f => simp [pathShift]
  | inr u => simp [pathShift]

omit [Fintype F] in
private theorem spin_probe (t : Wick.FermionVertex κ) (u : CVec)
    (ν : Fin 4) (lam : ℂ) (he : P.e ≠ 0) :
    HasDerivAt
      (fun s : ℝ => spinEntry P Φ D g φ α β lor t (u + s • (lam • cv (direction ν))))
      ((lam / -(P.e : ℂ)) * contactEntry P D g φ α β t ν) 0 := by
  by_cases ht : κ t.1 = .fermionCt
  · simp only [spinEntry, ht, ite_true, contactEntry]
    exact hasDerivAt_entry (kinetic_probe P Φ D (φ t) (level g t.1) u ν lam he) _ _
  · simp only [spinEntry, ht, ite_false, contactEntry, mul_zero]
    exact hasDerivAt_const _ _

omit [Fintype F] in
private theorem path_factor_probe (z : Option (ClosedLoop C)) (ν : Fin 4) (lam : ℂ)
    (pin : ℝ → Fin nf → Vec) (he : P.e ≠ 0) (hw : NoFermionPole Φ C w)
    (hpin : ∀ s t, psiComplex C (pin s) (pathShift w z ν lam s) t =
      psiComplex C p w t + if onPath C z t then s • (lam • cv (direction ν)) else 0)
    (j : Mark C) :
    HasDerivAt
      (fun s : ℝ => factor P Φ D g φ α β lor (pin s) (pathShift w z ν lam s) j)
      (if onMark z j then (lam / -(P.e : ℂ)) * replacement P Φ D g φ α β w ν j else 0) 0 := by
  rcases j with f | t
  · by_cases hf : onPath C z f.1
    · simp only [factor, pathShift, onMark, hf, ite_true, replacement]
      exact hasDerivAt_entry (electron_probe P Φ (φ f.1) (w (.inl f)) ν lam he
        (hw f (φ f.1))) _ _
    · simp only [factor, pathShift, onMark, hf, ite_false, add_zero]
      exact hasDerivAt_const _ _
  · by_cases ht : onPath C z t
    · simp only [factor, onMark, ht, ite_true, replacement, hpin]
      exact spin_probe P Φ D g φ α β lor t _ ν lam he
    · simp only [factor, onMark, ht, ite_false, hpin, add_zero]
      exact hasDerivAt_const _ _

private theorem network_derivative (z : Option (ClosedLoop C)) (ν : Fin 4) (lam : ℂ)
    (pin : ℝ → Fin nf → Vec) (he : P.e ≠ 0) (hw : NoFermionPole Φ C w)
    (hpin0 : pin 0 = p)
    (hpin : ∀ s t, psiComplex C (pin s) (pathShift w z ν lam s) t =
      psiComplex C p w t + if onPath C z t then s • (lam • cv (direction ν)) else 0) :
    HasDerivAt
      (fun s : ℝ => markedAmplitude P Φ D C g (pin s) q a b μ
        (pathShift w z ν lam s) ν none)
      ((lam / -(P.e : ℂ)) *
        (lineInsertions P Φ D C g p q a b μ w ν z +
          contactInsertions P Φ D C g p q a b μ w ν z)) 0 := by
  rw [all_insertions]
  simp only [marked_network, reduceCtorEq, ite_false, Option.some.injEq]
  have hp (s : ℝ) (α β : Wick.FermionVertex κ → Fin 4)
      (lor : Wick.PhotonSlot κ → Fin 4) :
      photonWeight P Φ D g α β lor q (pathShift w z ν lam s) a b μ =
        photonWeight P Φ D g α β lor q w a b μ := by
    simp [photonWeight, pathShift]
  simp only [hp]
  have hD := HasDerivAt.fun_sum (u := Finset.univ.filter (Preserves Φ C)) fun φ _ =>
    HasDerivAt.const_mul (loopWeight Φ C φ : ℂ) <|
      HasDerivAt.fun_sum (u := Finset.univ) fun α _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun β _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun lor _ =>
            HasDerivAt.const_mul (photonWeight P Φ D g α β lor q w a b μ) <|
              finite_product_probe (onMark z)
                (fun j s => factor P Φ D g φ α β lor (pin s) (pathShift w z ν lam s) j)
                (replacement P Φ D g φ α β w ν) (lam / -(P.e : ℂ))
                (path_factor_probe P Φ D g φ α β lor p w z ν lam pin he hw hpin)
  simp only [hpin0, pathShift_zero] at hD
  convert hD using 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lor _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem photonPole_zero (u : PhotonLine C)
    (h : denC P.mγ 0 (w (.inr u)) = 0 ∨ denC P.Λ 0 (w (.inr u)) = 0) :
    markedAmplitude P Φ D C g p q a b μ w 0 none = 0 ∧
      QED.LeptonFamilies.amplitude P Φ D g p q a b μ w 0 = 0 := by
  have hz : dProdC 0 [P.mγ, P.Λ] (w (.inr u)) = 0 := by
    rcases h with h | h <;> simp [dProdC, h]
  have hp (E : Counterterms F) (G : Grading κ) (α β : Wick.FermionVertex κ → Fin 4)
      (lor : Wick.PhotonSlot κ → Fin 4) :
      (∏ v : PhotonLine C, lifted P Φ E G α β lor (.inr v : Line C) (w (.inr v)) *
        dProdC 0 [P.mγ, P.Λ] (w (.inr v))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ u) (by rw [hz, mul_zero])
  constructor
  · simp only [markedAmplitude, hp, mul_zero, zero_mul, Finset.sum_const_zero]
  · unfold QED.LeptonFamilies.amplitude
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [mul_eq_zero]
    right
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ =>
      Finset.sum_eq_zero fun lor _ => ?_
    unfold QED.LeptonFamilies.colorTerm
    split
    · simp only [reduced, hp, mul_zero, zero_mul]
    · simp

private theorem amplitude_none (hw : NoFermionPole Φ C w) (ν : Fin 4) :
    markedAmplitude P Φ D C g p q a b μ w ν none =
      QED.LeptonFamilies.amplitude P Φ D g p q a b μ w 0 := by
  by_cases hs : Safe P Φ w
  · exact markedAmplitude_none P Φ D g p q w a b μ hs ν
  · have h : ∃ i m, ∃ _ : occurs P Φ i m, denC m 0 (w i) = 0 := by
      simpa only [Safe, not_forall, not_not] using hs
    obtain ⟨i, m, hm, hz⟩ := h
    rcases i with f | u
    · obtain ⟨x, rfl⟩ := hm
      exact absurd hz (hw f x)
    · have hmass : m = P.mγ ∨ m = P.Λ := hm
      have hzero : denC P.mγ 0 (w (.inr u)) = 0 ∨ denC P.Λ 0 (w (.inr u)) = 0 := by
        rcases hmass with rfl | rfl
        · exact .inl hz
        · exact .inr hz
      obtain ⟨h₁, h₂⟩ := photonPole_zero P Φ D g p q w a b μ u hzero
      rw [h₂, ← h₁]
      rfl

private theorem path_derivative (z : Option (ClosedLoop C)) (ν : Fin 4) (lam : ℂ)
    (pin : ℝ → Fin nf → Vec) (he : P.e ≠ 0) (hw : NoFermionPole Φ C w)
    (hpin0 : pin 0 = p)
    (hpin : ∀ s t, psiComplex C (pin s) (pathShift w z ν lam s) t =
      psiComplex C p w t + if onPath C z t then s • (lam • cv (direction ν)) else 0) :
    HasDerivAt (fun s : ℝ => -(P.e : ℂ) *
        QED.LeptonFamilies.amplitude P Φ D g (pin s) q a b μ (pathShift w z ν lam s) 0)
      (lam * (lineInsertions P Φ D C g p q a b μ w ν z +
        contactInsertions P Φ D C g p q a b μ w ν z)) 0 := by
  have hD := network_derivative P Φ D g p q w a b μ z ν lam pin he hw hpin0 hpin
  have hn : ∀ᶠ s : ℝ in 𝓝 0, NoFermionPole Φ C (pathShift w z ν lam s) := by
    apply eventually_all.mpr
    intro f
    apply eventually_all.mpr
    intro x
    have hc : Continuous (fun k : CVec => denC (Φ.mass x) 0 k) :=
      (differentiable_dotC.continuous.add continuous_const).sub continuous_const
    have hp : Continuous (fun s : ℝ => pathShift w z ν lam s (.inl f)) := by
      unfold pathShift
      dsimp only
      split
      · exact continuous_const.add (continuous_id.smul continuous_const)
      · exact continuous_const
    have h0 : pathShift w z ν lam 0 (.inl f) = w (.inl f) := by rw [pathShift_zero]
    exact (hc.comp hp).continuousAt.eventually_ne
      (by simpa only [Function.comp_apply, h0] using hw f x)
  have hA := hD.congr_of_eventuallyEq (f₁ := fun s =>
    QED.LeptonFamilies.amplitude P Φ D g (pin s) q a b μ (pathShift w z ν lam s) 0) (by
      filter_upwards [hn] with s hs
      exact (amplitude_none P Φ D g (pin s) q (pathShift w z ν lam s) a b μ hs ν).symm)
  convert hA.const_mul (-(P.e : ℂ)) using 1
  have he' : (P.e : ℂ) ≠ 0 := ofReal_ne_zero.mpr he
  field_simp

private theorem psi_path (z : Option (ClosedLoop C)) (ν : Fin 4) (lam : ℂ)
    (pin : ℝ → Fin nf → Vec)
    (h : ∀ s i, cv (pin s i) = cv (p i) +
      if z = none then s • (lam • cv (direction ν)) else 0)
    (s : ℝ) (t : Wick.FermionVertex κ) :
    psiComplex C (pin s) (pathShift w z ν lam s) t =
      psiComplex C p w t + if onPath C z t then s • (lam • cv (direction ν)) else 0 := by
  unfold psiComplex
  split
  · rename_i i hi
    have ht := tag_around C (.inr t)
    rw [hi, tag_open] at ht
    rw [onPath, ← ht]
    rw [h]
    by_cases hz : z = none
    · subst z
      simp only [ite_true]
    · rw [ite_eq_right hz, ite_eq_right (Ne.symm hz)]
  · simp only [pathShift]

/-- On a closed fermion cycle the derivative in any complex multiple of a
covariant momentum direction is the sum of the propagator insertions and
kinetic contacts, with the original amplitude multiplied by minus the charge. -/
theorem closed_pointwise_insertion : ClosedPointwiseInsertion (F := F) (κ := κ)
    (nf := nf) (na := na) := by
  intro P Φ D C g p q a b μ w ν z lam he hw
  have hpin : ∀ (s : ℝ) i, cv (p i) = cv (p i) +
      if (some z : Option (ClosedLoop C)) = none then s • (lam • cv (direction ν)) else 0 := by
    intro s i
    simp
  exact path_derivative P Φ D g p q w a b μ (some z) ν lam (fun _ => p) he hw rfl
    (psi_path p w (some z) ν lam (fun _ => p) hpin)

/-- On an open fermion path, or on a closed cycle, the derivative in a
real covariant momentum direction gives all ordinary line insertions and
kinetic contact insertions on that path or cycle. -/
theorem pointwise_insertion : PointwiseInsertion (F := F) (κ := κ)
    (nf := nf) (na := na) := by
  intro P Φ D C g p q a b μ w ν z he hw
  have hpin : ∀ s i, cv (shiftIncoming C z p ν s i) = cv (p i) +
      if z = none then s • ((1 : ℂ) • cv (direction ν)) else 0 := by
    intro s i
    unfold shiftIncoming
    by_cases hz : z = none
    · rw [ite_eq_left hz, ite_eq_left hz, cv_add, one_smul]
      congr 1
      funext j
      simp [cv, Pi.smul_apply, Complex.real_smul]
    · simp [hz]
  have hz : shiftIncoming C z p ν 0 = p := by
    funext i
    simp [shiftIncoming]
  have hh := path_derivative P Φ D g p q w a b μ z ν 1 (shiftIncoming C z p ν) he hw hz
    (psi_path p w z ν 1 (shiftIncoming C z p ν) hpin)
  have hp : pathShift w z ν 1 = shiftLines C z w ν := by
    funext s i
    cases i <;> simp [shiftLines, pathShift]
  rw [hp, one_mul] at hh
  exact hh

end

end QED.Textbook.Insertion

end
