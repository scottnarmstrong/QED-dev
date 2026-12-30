/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Textbook.InsertFactors
public import QED.FourLoop.PowerCounting.FrameTrace
import Mathlib.Tactic.Ring

/-!
# The continued amplitude written as the individual fermion factors
-/

@[expose] public section

open MeasureTheory Filter Topology Complex QED.WickModel QED.Graded QED.PowerCounting
open QED.PowerCounting.Frame QED.Dirac QED.TwoLoop.Bridge QED.ChainProof.RepsIntBB
open QED.ChainProof.SetALinkV QED.LeptonFamilies Matrix QED.GradedProof.X0
open QED.Integration.ThreeLoop
open scoped Classical Matrix.Norms.Operator

namespace QED.Textbook.Insertion

noncomputable section

variable {N nf na : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf na κ}
variable {F : Type} (P : Params) (Φ : Lepton.Flavors F) (D : Counterterms F)
variable (g : Grading κ) (φ : Flavoring F κ)
variable (α β : Wick.FermionVertex κ → Fin 4) (lor : Wick.PhotonSlot κ → Fin 4)
variable (p : Fin nf → Vec) (q : Fin na → Vec) (w : Line C → CVec)
variable (a b : Fin nf → Fin 4) (μ : Fin na → Fin 4)

private theorem psi_real (k : Line C → Vec) (t : Wick.FermionVertex κ) :
    psiComplex C p (fun i => cv (k i)) t = cv (psiMomentum₂ C p k t) := by
  unfold psiComplex psiMomentum₂
  split <;> split
  · rename_i i hi j hj
    rw [Sum.inl.inj (hi.symm.trans hj)]
  · rename_i i hi j hj
    rw [hi] at hj
    contradiction
  · rename_i i hi j hj
    rw [hi] at hj
    contradiction
  · rfl

/-- The continued spin vertex, evaluated at real momentum, is the original
graded vertex with that fermion's flavour. -/
theorem spinEntry_real (t : Wick.FermionVertex κ) (x : Vec) :
    spinEntry P Φ D g φ α β lor t (cv x) =
      QED.PowerCounting.vertex P D g α β lor (φ t) (Φ.mass (φ t)) t.1
        (fun _ => x) 0 := by
  by_cases ht : κ t.1 = .fermionCt
  · rw [spinEntry, ite_eq_left ht]
    unfold kineticVertex QED.PowerCounting.vertex Wick.vertexFactor
    simp only [slashC_cv]
    split
    · rename_i h
      simp [ht] at h
    · rename_i h
      simp [ht] at h
    · simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_mul, neg_mul]
    · rename_i h
      simp [ht] at h
  · rw [spinEntry, ite_eq_right ht]
    unfold QED.PowerCounting.vertex Wick.vertexFactor
    split
    · rfl
    · rfl
    · rename_i h
      exact absurd h ht
    · rename_i h
      exact absurd h t.2

private theorem spinEntry_at (k : Line C → Vec) (t : Wick.FermionVertex κ) :
    spinEntry P Φ D g φ α β lor t (psiComplex C p (fun i => cv (k i)) t) =
      spinAt P Φ D g α β lor p q k φ t := by
  rw [psi_real, spinEntry_real, spinAt, at_vertex_eq (p := psiMomentum₂ C p k)]

private theorem differentiable_spinEntry (t : Wick.FermionVertex κ) :
    Differentiable ℂ (spinEntry P Φ D g φ α β lor t) := by
  unfold spinEntry
  split
  · simp only [kineticVertex, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact (differentiable_const _).mul
      (((differentiable_const _).mul (Polarization.slash_diff _ _)).add (differentiable_const _))
  · exact differentiable_const _

private theorem axis_spinEntry (t : Wick.FermionVertex κ) :
    Continues (fun s => spinAt P Φ D g α β lor p q (sliced w s) φ t)
      (spinEntry P Φ D g φ α β lor t (psiComplex C p w t)) := by
  cases h : C.1.1 (.inr t) with
  | inl i =>
    have hh (s : ℝ) : psiMomentum₂ C p (sliced w s) t = p i := by
      unfold psiMomentum₂
      split
      · rename_i j hj
        rw [Sum.inl.inj (hj.symm.trans h)]
      · rename_i _ hh
        simp [h] at hh
    have hψ : psiComplex C p w t = cv (p i) := by
      unfold psiComplex
      split
      · rename_i j hj
        rw [Sum.inl.inj (hj.symm.trans h)]
      · rename_i u hu
        rw [h] at hu
        contradiction
    simp only [spinAt, at_vertex_eq, hh, hψ, spinEntry_real]
    exact Continues.const _
  | inr u =>
    let f : FermionLine C := ⟨t, by simp [h]⟩
    have hh (s : ℝ) : psiMomentum₂ C p (sliced w s) t = sliced w s (.inl f) :=
      internal_psi p _ f
    have hψ : psiComplex C p w t = w (.inl f) := by
      unfold psiComplex
      split
      · rename_i j hj
        rw [h] at hj
        contradiction
      · rfl
    simp only [spinAt, at_vertex_eq, hh, hψ, sliced, ← spinEntry_real]
    exact axis_entire _ (differentiable_spinEntry P Φ D g φ α β lor t)

private theorem axis_electron (h : Safe P Φ w) (f : FermionLine C) :
    Continues
      (fun s => electronAt {P with ε := prescriptionAt s} Φ α β (sliced w s) φ f)
      (electron Φ (φ f.1) (w (.inl f)) (β f.1) (α f.tail)) := by
  have ha := (axis_inv one_ne_zero (w (.inl f)) (h (.inl f) _ ⟨φ f.1, rfl⟩))
  have hb : Differentiable ℂ (fun v : CVec => numC (Φ.mass (φ f.1)) v (β f.1) (α f.tail)) := by
    exact (differentiable_const _).sub (Polarization.slash_diff _ _)
  have hh := (Continues.const (1 / I : ℂ)).mul (ha.mul (axis_entire (w (.inl f)) hb))
  convert hh using 1
  · funext s
    unfold electronAt sliced
    rw [← epC_cv]
    simp only [epC, Matrix.smul_apply, smul_eq_mul, one_mul]
  · rfl

private def localTerm : ℂ :=
  matchLegs α β lor a b μ C *
    (lightBoundary P Φ D g α β lor q C *
      ∏ u : PhotonLine C,
        lifted P Φ D g α β lor (.inr u : Line C) (w (.inr u)) *
          dProdC 0 [P.mγ, P.Λ] (w (.inr u))) *
    ((∏ t : Wick.FermionVertex κ,
      spinEntry P Φ D g φ α β lor t (psiComplex C p w t)) *
      ∏ f : FermionLine C, electron Φ (φ f.1) (w (.inl f)) (β f.1) (α f.tail))

private theorem local_continues (h : Safe P Φ w) :
    Continues (fun s => raw {P with ε := prescriptionAt s} Φ D g α β lor p q
      (sliced w s) a b μ φ) (localTerm P Φ D g φ α β lor p q w a b μ) := by
  have hp := Continues.prod Finset.univ fun (u : PhotonLine C) _ => by
    apply (axis_number P Φ D g α β lor w (.inr u)).mul
    refine axis_list one_ne_zero (w (.inr u)) (l := [P.mγ, P.Λ]) ?_
    intro m hm
    apply h
    simpa only [occurs, Sum.elim_inr, List.mem_cons, List.not_mem_nil, or_false] using hm
  have hs := Continues.prod Finset.univ fun t _ =>
    axis_spinEntry P Φ D g φ α β lor p q w t
  have hf := Continues.prod Finset.univ fun f _ =>
    axis_electron P Φ φ α β w h f
  unfold localTerm
  have hh := ((Continues.const (matchLegs α β lor a b μ C)).mul
    ((Continues.const (lightBoundary P Φ D g α β lor q C)).mul hp)).mul (hs.mul hf)
  convert hh using 1
  funext s
  simp only [raw, split_vertices, one_mul]
  rw [show (∏ u : PhotonLine C, numerators P Φ D g α β lor C (.inr u) (axis (w (.inr u)) s) *
      dProd (prescriptionAt s) [P.mγ, P.Λ] (axis (w (.inr u)) s)) =
      ∏ u : PhotonLine C, lightNum {P with ε := prescriptionAt s} Φ D g α β lor u
        (sliced w s (.inr u)) * dProd (prescriptionAt s) [P.mγ, P.Λ] (sliced w s (.inr u)) by rfl]
  have hlight := collect_light {P with ε := prescriptionAt s} Φ D g α β lor q
    (sliced w s) (prescription_pos s).ne'
  change (∏ a, lightAt {P with ε := prescriptionAt s} Φ D g α β lor q (sliced w s) a) *
      (∏ u, photonAt {P with ε := prescriptionAt s} lor (sliced w s) u) =
    lightBoundary P Φ D g α β lor q C * ∏ u : PhotonLine C,
      lightNum {P with ε := prescriptionAt s} Φ D g α β lor u (sliced w s (.inr u)) *
        dProd (prescriptionAt s) [P.mγ, P.Λ] (sliced w s (.inr u)) at hlight
  rw [← hlight]
  have hsEq : (∏ t, spinAt {P with ε := prescriptionAt s} Φ D g α β lor p q
      (sliced w s) φ t) = ∏ t, spinAt P Φ D g α β lor p q (sliced w s) φ t := rfl
  rw [hsEq]
  ring

private theorem color_continues (h : Safe P Φ w) (x : Color C F) :
    Continues (fun s => raw {P with ε := prescriptionAt s} Φ D g α β lor p q
      (sliced w s) a b μ (coloring Φ x))
      (boundary P Φ (carry P Φ D g (coloring Φ x)) (spot κ) α β lor p q a b μ C *
        colorTerm P Φ D g α β lor w 0 x) := by
  let E := carry P Φ D g (coloring Φ x)
  let G := spot κ
  have he (s : ℝ) := unweighted {P with ε := prescriptionAt s} Φ E G α β lor p q
    (sliced w s) a b μ (carry_shared P Φ D g (coloring Φ x)) (prescription_pos s).ne'
    (valid Φ x)
  by_cases hp : Permitted α β C
  · rw [colorTerm, ite_eq_left hp]
    have hs := axis_skeleton P Φ E G α β lor w one_ne_zero h
    have hf := Continues.prod Finset.univ fun (f : FermionLine C) _ => by
      have hh := axis_inv one_ne_zero (w (.inl f)) (h (.inl f) _ ⟨coloring Φ x f.1,rfl⟩)
      have he := (Continues.const ((Φ.mass (coloring Φ x f.1) : ℂ) ^
        massCount α β f)).mul hh
      simpa only [one_mul, labelFactor, kernels, massFactor, dProd, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, sliced, denC_cv] using he
    have hh := (Continues.const (boundary P Φ E G α β lor p q a b μ C)).mul (hs.mul hf)
    convert hh using 1
    funext s
    rw [← raw_local {P with ε := prescriptionAt s} Φ D g α β lor p q
      (sliced w s) a b μ (coloring Φ x)]
    change raw {P with ε := prescriptionAt s} Φ E G α β lor p q
      (sliced w s) a b μ (coloring Φ x) = _
    rw [he s]
    simp only [one_mul, massFactor, dProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rfl
    rfl
  · rw [colorTerm, ite_eq_right hp, mul_zero]
    have hz (s : ℝ) : raw {P with ε := prescriptionAt s} Φ D g α β lor p q
        (sliced w s) a b μ (coloring Φ x) = 0 := by
      rw [← raw_local {P with ε := prescriptionAt s} Φ D g α β lor p q (sliced w s)
        a b μ (coloring Φ x)]
      change raw {P with ε := prescriptionAt s} Φ E G α β lor p q
        (sliced w s) a b μ (coloring Φ x) = 0
      rw [he s, skeleton,
        forbidden {P with ε := prescriptionAt s} Φ E G α β lor hp
          (fun f => sliced w s (.inl f)), zero_mul, zero_mul, mul_zero]
    simp only [hz]
    exact Continues.const _

variable [Fintype F]

/-- Away from the poles, the continued amplitude is exactly the sum of the
original separate vertex and propagator factors. -/
theorem markedAmplitude_none (h : Safe P Φ w) (ν : Fin 4) :
    markedAmplitude P Φ D C g p q a b μ w ν none =
      QED.LeptonFamilies.amplitude P Φ D g p q a b μ w 0 := by
  unfold markedAmplitude QED.LeptonFamilies.amplitude
  rw [color_sum]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun lor _ => ?_
  simp only [reduceCtorEq, ite_false]
  exact (local_continues P Φ D g (coloring Φ x) α β lor p q w a b μ h).unique
    (color_continues P Φ D g α β lor p q w a b μ h x) fun _ => rfl

end

end QED.Textbook.Insertion

end
