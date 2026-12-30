/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertPhotonFactors
public import QED.Textbook.InsertMatch
public import QED.Textbook.InsertContactCarried
import Mathlib.Tactic.Ring

/-!
# The amplitude of the labelled ordinary insertion
-/

@[expose] public section

open Complex QED.WickModel QED.Graded QED.PowerCounting QED.PowerCounting.Frame
open QED.LeptonFamilies QED.Dirac QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open scoped Classical Matrix

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} [Fintype F]
variable (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F) (g : Grading κ)
variable (p : Fin nf → Vec) (q : Fin na → Vec) (w : Line C → CVec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4) (ν : Fin 4)
variable (f : FermionLine C)

private def appendIndices :
    (Index κ × (Fin 4 × Fin 4 × Fin 4)) ≃ Index (appendGauge κ) where
  toFun z :=
    (appendIndex (fermionAppend κ) z.1.1 z.2.1,
      appendIndex (fermionAppend κ) z.1.2.1 z.2.2.1,
      appendIndex (photonAppend κ) z.1.2.2 z.2.2.2)
  invFun z :=
    let x := (appendIndexEquiv (fermionAppend κ)).symm z.1
    let y := (appendIndexEquiv (fermionAppend κ)).symm z.2.1
    let u := (appendIndexEquiv (photonAppend κ)).symm z.2.2
    ((x.1, y.1, u.1), (x.2, y.2, u.2))
  left_inv z := by
    obtain ⟨⟨α, β, lor⟩, i, j, u⟩ := z
    let x := (appendIndexEquiv (fermionAppend κ)).symm
      ((appendIndexEquiv (fermionAppend κ)) (α, i))
    let y := (appendIndexEquiv (fermionAppend κ)).symm
      ((appendIndexEquiv (fermionAppend κ)) (β, j))
    let r := (appendIndexEquiv (photonAppend κ)).symm
      ((appendIndexEquiv (photonAppend κ)) (lor, u))
    change ((x.1, y.1, r.1), (x.2, y.2, r.2)) = ((α, β, lor), (i, j, u))
    simp only [x, y, r, Equiv.symm_apply_apply]
  right_inv z := by
    obtain ⟨α, β, lor⟩ := z
    change (((appendIndexEquiv (fermionAppend κ))
      ((appendIndexEquiv (fermionAppend κ)).symm α)),
      ((appendIndexEquiv (fermionAppend κ))
        ((appendIndexEquiv (fermionAppend κ)).symm β)),
      ((appendIndexEquiv (photonAppend κ))
        ((appendIndexEquiv (photonAppend κ)).symm lor))) = _
    simp only [Equiv.apply_symm_apply]

private def oneTerm (x : Color C F) (z : Index κ) (m : Option (Mark C)) : ℂ :=
  let φ := coloring Φ x
  let α := z.1
  let β := z.2.1
  let lor := z.2.2
  matchLegs α β lor a b μ C * photonFactors P Φ D C g α β lor q w *
    ((∏ t : Wick.FermionVertex κ,
      if m = some (.inr t) then contactEntry P D g φ α β t ν else
        spinEntry P Φ D g φ α β lor t (psiComplex C p w t)) *
      ∏ u : FermionLine C,
        (if m = some (.inl u) then electron Φ (φ u.1) (w (.inl u)) * probeVertex P ν *
          electron Φ (φ u.1) (w (.inl u)) else
          electron Φ (φ u.1) (w (.inl u))) (β u.1) (α u.tail))

private theorem marked_sum (m : Option (Mark C)) :
    markedAmplitude P Φ D C g p q a b μ w ν m =
      ∑ x : Color C F, (∏ z, (Φ.coeff (x z) : ℂ)) *
        ∑ z : Index κ, oneTerm P Φ D g p q w a b μ ν x z m := by
  unfold markedAmplitude
  rw [color_sum]
  simp only [oneTerm, Fintype.sum_prod_type, photonFactors]

omit [Fintype F] in
private theorem spin_product (x : Color C F) (z : Index κ) (i j nu : Fin 4) :
    (∏ t : Wick.FermionVertex (appendGauge κ),
      spinEntry P Φ D (appendGrading g) (coloring Φ (colorAppend f F x))
        (appendIndex (fermionAppend κ) z.1 i)
        (appendIndex (fermionAppend κ) z.2.1 j)
        (appendIndex (photonAppend κ) z.2.2 nu) t
        (psiComplex (appendInsertion C f) p (fun i => w (sourceLine f i)) t)) =
      (∏ t : Wick.FermionVertex κ,
        spinEntry P Φ D g (coloring Φ x) z.1 z.2.1 z.2.2 t (psiComplex C p w t)) *
          probeVertex P nu i j := by
  rw [← Equiv.prod_comp (fermionAppend κ), Fintype.prod_sum_type]
  simp only [Fintype.prod_unique (ι := Unit)]
  rw [show (default : Unit) = () from rfl]
  have he (t : Wick.FermionVertex κ) : fermionAppend κ (.inl t) = oldFermion t := rfl
  have hn : fermionAppend κ (.inr ()) = newFermion κ := rfl
  simp only [he, hn, psiComplex_append]
  have hS (t : Wick.FermionVertex κ) := spinEntry_append_old P Φ D g
    (coloring Φ x) z.1 z.2.1 z.2.2 (coloring Φ (colorAppend f F x))
    (flavor_append_old f Φ x) i j nu t (psiComplex C p w t)
  simp only [hS, spinEntry_append_new]

private def oldProp (x : Color C F) (z : Index κ) (u : FermionLine C) : ℂ :=
  electron Φ (coloring Φ x u.1) (w (.inl u)) (z.2.1 u.1) (z.1 u.tail)

private def preProp (x : Color C F) (z : Index κ) (i : Fin 4) : ℂ :=
  electron Φ (coloring Φ x f.1) (w (.inl f)) (z.2.1 f.1) i

private def postProp (x : Color C F) (z : Index κ) (j : Fin 4) : ℂ :=
  electron Φ (coloring Φ x f.1) (w (.inl f)) j (z.1 f.tail)

omit [Fintype F] in
private theorem fermion_product (x : Color C F) (z : Index κ) (i j : Fin 4) :
    (∏ t : FermionLine (appendInsertion C f),
      electron Φ (coloring Φ (colorAppend f F x) t.1) (w (sourceLine f (.inl t)))
        (appendIndex (fermionAppend κ) z.2.1 j t.1)
        (appendIndex (fermionAppend κ) z.1 i t.tail)) =
      (∏ t : FermionLine C,
        if t = f then preProp Φ w f x z i else oldProp Φ w x z t) *
          postProp Φ w f x z j := by
  rw [← Equiv.prod_comp (fermionLineAppend f), Fintype.prod_sum_type]
  simp only [Fintype.prod_unique (ι := Unit)]
  rw [show (default : Unit) = () from rfl]
  have he (t : FermionLine C) : fermionLineAppend f (.inl t) = oldFermionLine f t := rfl
  have hn : fermionLineAppend f (.inr ()) = newFermionLine f := rfl
  simp only [he, hn]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : t = f
    · subst t
      rw [ite_eq_left rfl, oldFermionLine_tail_marked]
      change electron Φ (coloring Φ (colorAppend f F x) (oldFermion f.1))
        (w (sourceLine f (oldLine f (.inl f))))
        (appendIndex (fermionAppend κ) z.2.1 j (oldFermion f.1))
        (appendIndex (fermionAppend κ) z.1 i (newFermion κ)) = _
      rw [sourceLine_old, flavor_append_old]
      unfold preProp
      rw [← show fermionAppend κ (.inl f.1) = oldFermion f.1 by rfl,
        ← show fermionAppend κ (.inr ()) = newFermion κ by rfl]
      simp only [appendIndex_old, appendIndex_new]
    · rw [ite_eq_right ht, oldFermionLine_tail_other f t ht]
      change electron Φ (coloring Φ (colorAppend f F x) (oldFermion t.1))
        (w (sourceLine f (oldLine f (.inl t))))
        (appendIndex (fermionAppend κ) z.2.1 j (oldFermion t.1))
        (appendIndex (fermionAppend κ) z.1 i (oldFermion t.tail)) = _
      rw [sourceLine_old, flavor_append_old]
      unfold oldProp
      rw [← show fermionAppend κ (.inl t.1) = oldFermion t.1 by rfl,
        ← show fermionAppend κ (.inl t.tail) = oldFermion t.tail by rfl]
      simp only [appendIndex_old]
  · rw [newFermionLine_tail]
    change electron Φ (coloring Φ (colorAppend f F x) (newFermion κ))
      (w (sourceLine f (newLine f)))
      (appendIndex (fermionAppend κ) z.2.1 j (newFermion κ))
      (appendIndex (fermionAppend κ) z.1 i (oldFermion f.tail)) = _
    rw [sourceLine_new, flavor_append_new]
    unfold postProp
    rw [← show fermionAppend κ (.inr ()) = newFermion κ by rfl,
      ← show fermionAppend κ (.inl f.tail) = oldFermion f.tail by rfl]
    simp only [appendIndex_old, appendIndex_new]

private theorem marked_prod {Y : Type} [Fintype Y] [DecidableEq Y] (f : Y) (u : Y → ℂ) (c : ℂ) :
    (∏ y, if y = f then c else u y) = c * ∏ y ∈ Finset.univ.erase f, u y := by
  rw [← Finset.mul_prod_erase Finset.univ (fun y => if y = f then c else u y)
    (Finset.mem_univ f)]
  simp only [ite_true]
  congr 1
  exact Finset.prod_congr rfl fun y hy => ite_eq_right (Finset.mem_erase.mp hy).1

omit [Fintype F] in
private theorem marked_matrix_sum (x : Color C F) (z : Index κ) (W : ℂ) :
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ nu' : Fin 4,
      if nu' = ν then W * probeVertex P ν i j *
        ((∏ t : FermionLine C,
          if t = f then preProp Φ w f x z i else oldProp Φ w x z t) *
            postProp Φ w f x z j) else 0) =
      W * ∏ t : FermionLine C, if t = f then
        (electron Φ (coloring Φ x f.1) (w (.inl f)) * probeVertex P ν *
          electron Φ (coloring Φ x f.1) (w (.inl f))) (z.2.1 f.1) (z.1 f.tail)
        else oldProp Φ w x z t := by
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hp (i : Fin 4) := marked_prod f (oldProp Φ w x z) (preProp Φ w f x z i)
  have hq := marked_prod f (oldProp Φ w x z)
    ((electron Φ (coloring Φ x f.1) (w (.inl f)) * probeVertex P ν *
      electron Φ (coloring Φ x f.1) (w (.inl f))) (z.2.1 f.1) (z.1 f.tail))
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, W * probeVertex P ν i j *
        ((preProp Φ w f x z i * ∏ t ∈ Finset.univ.erase f, oldProp Φ w x z t) *
          postProp Φ w f x z j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun k : ℂ => W * probeVertex P ν i j *
        (k * postProp Φ w f x z j)) (hp i)
    _ = _ := by
      refine Eq.trans ?_ (congrArg (fun k : ℂ => W * k) hq.symm)
      simp only [preProp, postProp, Matrix.mul_apply]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring

omit [Fintype F] in
private theorem ordinary_index_sum (x : Color C F) (z : Index κ)
    (h : ∀ (u : PhotonLine C) (m : ℝ), m ∈ [P.mγ, P.Λ] → denC m 0 (w (.inr u)) ≠ 0) :
    (∑ r : Fin 4 × Fin 4 × Fin 4,
      oneTerm P Φ D (appendGrading g) p (Fin.snoc q 0) (fun i => w (sourceLine f i))
        a b (Fin.snoc μ ν) ν (colorAppend f F x) (appendIndices (z, r)) none) =
    oneTerm P Φ D g p q w a b μ ν x z (some (.inl f)) := by
  let W := matchLegs z.1 z.2.1 z.2.2 a b μ C * photonFactors P Φ D C g z.1 z.2.1 z.2.2 q w *
    ∏ t : Wick.FermionVertex κ,
      spinEntry P Φ D g (coloring Φ x) z.1 z.2.1 z.2.2 t (psiComplex C p w t)
  have he (i j nu' : Fin 4) :
      oneTerm P Φ D (appendGrading g) p (Fin.snoc q 0) (fun i => w (sourceLine f i))
        a b (Fin.snoc μ ν) ν (colorAppend f F x) (appendIndices (z, (i, j, nu'))) none =
      if nu' = ν then W * probeVertex P ν i j *
        ((∏ t : FermionLine C,
          if t = f then preProp Φ w f x z i else oldProp Φ w x z t) *
            postProp Φ w f x z j) else 0 := by
    simp only [oneTerm, appendIndices, Equiv.coe_fn_mk, reduceCtorEq, ite_false]
    rw [matchLegs_append, photonFactors_append P Φ D g z.1 z.2.1 z.2.2 f q w i j nu' h,
      spin_product, fermion_product]
    by_cases he : nu' = ν
    · subst nu'
      simp only [ite_true, W]
      ring
    · simp only [he, ite_false, zero_mul]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, he]
  rw [marked_matrix_sum P Φ w ν f x z W]
  have hprod : (∏ t : FermionLine C, if t = f then
      (electron Φ (coloring Φ x f.1) (w (.inl f)) * probeVertex P ν *
        electron Φ (coloring Φ x f.1) (w (.inl f))) (z.2.1 f.1) (z.1 f.tail)
      else oldProp Φ w x z t) =
      ∏ t : FermionLine C, (if f = t then
        electron Φ (coloring Φ x t.1) (w (.inl t)) * probeVertex P ν *
          electron Φ (coloring Φ x t.1) (w (.inl t))
        else electron Φ (coloring Φ x t.1) (w (.inl t))) (z.2.1 t.1) (z.1 t.tail) := by
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : t = f
    · subst t
      simp only [ite_true]
    · simp only [ite_eq_right ht, ite_eq_right (Ne.symm ht), oldProp]
  rw [hprod]
  simp only [oneTerm, reduceCtorEq, Option.some.injEq, Sum.inl.injEq, ite_false, W]
  ring

omit [Fintype F] in
/-- Each subdivided line carries exactly the masses of its original line. -/
theorem append_carried (i : Line (appendInsertion C f)) (m : ℝ) :
    Carried P Φ i m ↔ Carried P Φ (sourceLine f i) m := by
  obtain ⟨r, rfl⟩ := (lineAppend f).surjective i
  rcases r with t | u
  · rw [lineAppend_old, sourceLine_old]
    rcases t with t | t
    · change (∃ x, (tag (appendInsertion C f) (.inr (oldFermion t.1)) = none →
          x = Φ.openLine) ∧ Φ.mass x = m) ↔
        ∃ x, (tag C (.inr t.1) = none → x = Φ.openLine) ∧ Φ.mass x = m
      rw [← spinAppend_internal (nf := nf), tag_append_old]
      cases tag C (.inr t.1) <;> simp
    · rfl
  · have hu : u = () := Subsingleton.elim _ _
    subst u
    rw [lineAppend_new, sourceLine_new]
    change (∃ x, (tag (appendInsertion C f) (.inr (newFermion κ)) = none →
          x = Φ.openLine) ∧ Φ.mass x = m) ↔
      ∃ x, (tag C (.inr f.1) = none → x = Φ.openLine) ∧ Φ.mass x = m
    have ht : tag (appendInsertion C f) (.inr (newFermion κ)) =
        tag (appendInsertion C f) (.inr (oldFermion f.1)) := by
      unfold tag orbit
      exact congrArg (classify (appendInsertion C f)) (Quotient.sound (sameCycle_append_new f).symm)
    rw [ht, ← spinAppend_internal (nf := nf), tag_append_old]
    cases tag C (.inr f.1) <;> simp

/-- At corresponding complex line momenta the amplitude of the labelled insertion
is precisely the original amplitude with its marked propagator replaced by the
product of two propagators and the distinguished gauge vertex. -/
theorem ordinary_amplitude [DecidableEq F] (h : LineSafe P Φ w) :
    markedAmplitude P Φ D C g p q a b μ w ν (some (.inl f)) =
      QED.LeptonFamilies.amplitude P Φ D (appendGrading g) p (Fin.snoc q 0)
        a b (Fin.snoc μ ν) (fun i => w (sourceLine f i)) 0 := by
  have hB : LineSafe P Φ (fun i => w (sourceLine f i)) :=
    fun i m hm => h (sourceLine f i) m ((append_carried P Φ f i m).mp hm)
  rw [← markedAmplitude_none_carried P Φ D (appendGrading g) p (Fin.snoc q 0)
    (fun i => w (sourceLine f i)) a b (Fin.snoc μ ν) hB ν, marked_sum, marked_sum]
  refine Fintype.sum_equiv (colorAppend f F) _ _ fun x => ?_
  rw [loopWeights_append, ← Equiv.sum_comp (appendIndices (κ := κ))]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply congrArg (fun k : ℂ => (∏ z, (Φ.coeff (x z) : ℂ)) * k)
  refine Finset.sum_congr (M := ℂ) (s₁ := (Finset.univ : Finset (Index κ))) rfl
    fun z _ => ?_
  symm
  apply ordinary_index_sum
  intro u m hm
  exact h (.inr u) m (by
    simpa only [Carried, Sum.elim_inr, List.mem_cons, List.not_mem_nil, or_false] using hm)

end

end QED.Textbook.Insertion

end
