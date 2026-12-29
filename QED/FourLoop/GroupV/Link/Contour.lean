/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import QED.FourLoop.GroupV.Link.Entries

/-!
# Change of the contour at fixed Schwinger parameters
-/

@[expose] public section

open QED QED.Dirac QED.Algebra.DiracTrace QED.ThreeLoopD.SetDTrace QED.ThreeLoopE.SetETrace
open MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace QED.FourLoop.GroupV.Link

noncomputable section

section

/-- A matrix for each line. -/
private abbrev Propagators (u : PlacedWord) := Fin u.sites.length → SeSpinMatrix

/-- The slash is a continuous linear map on complex momenta. -/
private def slashCLM : Reference.ComplexMomentum →L[ℂ] SeSpinMatrix :=
  ∑ μ : Fin 4, (∑ ν : Fin 4,
    (QED.Minkowski.metric μ ν : ℂ) • (ContinuousLinearMap.proj ν :
        Reference.ComplexMomentum →L[ℂ] ℂ)).smulRight (gamma μ)

private theorem slashCLM_apply (p : Reference.ComplexMomentum) : slashCLM p = slashV p := by
  simp [slashCLM, slashV, smul_eq_mul]

/-- The Minkowski square in temporal and spatial coordinates. -/
private theorem dot_square (p : Reference.ComplexMomentum) : dotV p p = -p 0 ^ 2 + ∑ j : Fin 3,
    p j.succ ^ 2 := by
  simp [dotV, QED.Minkowski.metric, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

/-- The electron propagator without the sign. -/
private def electron (p : Reference.ComplexMomentum) : SeSpinMatrix :=
  (dotV p p + 1)⁻¹ • sdUnitNumerator p

/-- The propagators of the lines between the vertices; there is none after the last vertex. -/
private def propagators (u : PlacedWord) (z : ℝ) (ξ : Photon → Reference.ComplexMomentum) :
    Propagators u :=
  fun i => if i.val + 1 < u.sites.length then electron (lineMomentum u z ξ i) else 0

/-- The electron propagator with its derivative in the momentum transfer. -/
private def dualProp (p : SeSpinMatrix) (c : ℂ) (b : Fin 3) : SeCtDual :=
  (p, -(c • (p * gamma b.succ * p)))

/-- The factors of the lines with mass insertions, from given propagators. -/
private def gapFrom (u : PlacedWord) (a : u.Insertions) (S : Propagators u) : LineFactor :=
  fun i _ c b => if hi : i < u.sites.length then
    (-dualProp (S ⟨i, hi⟩) c b) ^ ((a ⟨i, hi⟩).val + 1)
    else 1

/-- The spin factor is a polynomial in the undifferentiated electron propagators. -/
private def spinFrom (q : Projection) (u : PlacedWord) (a : u.Insertions) (S : Propagators u) : ℂ :=
  projection q (lineMatrix u 0 0 1 (gapFrom u a S))

/-- Substituting the propagators recovers the spin factor at the given momenta. -/
private theorem spinFrom_propagators (q : Projection) (u : PlacedWord) (a : u.Insertions) (z :
    ℝ) (ξ : Photon → Reference.ComplexMomentum) :
    spinFrom q u a (propagators u z ξ) = projection q (lineMatrix u z ξ 1 (bareLine u a)) := by
  unfold spinFrom
  refine congrArg (projection q) ?_
  funext b μ
  unfold lineMatrix
  apply Finset.sum_congr rfl
  intro r _
  refine congrArg (fun m : SeCtDual => (∏ l, sdTraceMetricSign (r l)) • m) ?_
  refine congrArg (fun l : List SeCtDual => l.reverse.prod) ?_
  refine congrArg List.ofFn ?_
  funext i
  have hi : i.val < u.sites.length := i.isLt
  by_cases hl : i.val + 1 = u.sites.length
  · simp [hl]
  · have hg : i.val + 1 < u.sites.length := by omega
    simp only [ite_eq_right hl, gapFrom, bareLine, dite_eq_left hi, propagators, ite_eq_left hg,
      electron, seCtProp]
    rfl

section DualCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Both matrix components of a dual number are complex differentiable. -/
private def DualDiffAt (f : E → SeCtDual) (p : E) : Prop :=
  DifferentiableAt ℂ (fun s => (f s).fst) p ∧ DifferentiableAt ℂ (fun s => (f s).snd) p

/-- A constant is differentiable. -/
private theorem DualDiffAt.const (c : SeCtDual) (p : E) :
    DualDiffAt (fun _ : E => c) p :=
  ⟨differentiableAt_const _, differentiableAt_const _⟩

/-- The product of differentiable functions is differentiable. -/
private theorem DualDiffAt.mul {f g : E → SeCtDual} {p : E}
    (hf : DualDiffAt f p) (hg : DualDiffAt g p) :
    DualDiffAt (fun s => f s * g s) p := by
  constructor
  · simp only [TrivSqZeroExt.fst_mul]
    exact hf.1.fun_mul hg.1
  · simp only [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    exact (hf.1.fun_mul hg.2).fun_add (hf.2.fun_mul hg.1)

/-- The powers of a differentiable function are differentiable. -/
private theorem DualDiffAt.pow {f : E → SeCtDual} {p : E} (hf : DualDiffAt f p)
    (n : ℕ) : DualDiffAt (fun s => f s ^ n) p := by
  induction n with
  | zero => simpa only [pow_zero] using DualDiffAt.const 1 p
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem DualDiffAt.listProd {p : E} (l : List (E → SeCtDual))
    (h : ∀ f ∈ l, DualDiffAt f p) : DualDiffAt (fun s => (l.map (· s)).prod) p := by
  induction l with
  | nil => exact DualDiffAt.const 1 p
  | cons f l ih =>
    exact (h f List.mem_cons_self).mul (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

/-- The factor of a line is differentiable as a function of the propagators. -/
private theorem dualDiffAt_gapFrom (u : PlacedWord) (a : u.Insertions) (S : Propagators u)
    (i : Fin u.sites.length) (p : Reference.ComplexMomentum) (c : ℂ) (b : Fin 3) :
    DualDiffAt (fun R : Propagators u => gapFrom u a R i p c b) S := by
  have heq (R : Propagators u) :
      gapFrom u a R i p c b = (-dualProp (R i) c b) ^ ((a i).val + 1) := by
    unfold gapFrom
    rw [dite_eq_left i.isLt]
  simp only [heq]
  have hR : DifferentiableAt ℂ (fun R : Propagators u => R i) S :=
    (ContinuousLinearMap.proj (R := ℂ) i : Propagators u →L[ℂ] SeSpinMatrix).differentiableAt
  have hd : DualDiffAt (fun R : Propagators u => -dualProp (R i) c b) S := by
    change DifferentiableAt ℂ (fun R => -R i) S ∧
      DifferentiableAt ℂ (fun R => - -(c • (R i * gamma b.succ * R i))) S
    exact ⟨hR.fun_neg, by
      simp only [neg_neg]
      exact ((hR.mul_const (gamma b.succ)).fun_mul hR).fun_const_smul c⟩
  exact hd.pow _

/-- The ordered products and the photon-index contraction preserve differentiability. -/
private theorem dualDiffAt_matrixFrom (u : PlacedWord) (a : u.Insertions) (S : Propagators u)
    (b : Fin 3) (μ : Fin 4) :
    DualDiffAt (fun R : Propagators u => lineMatrix u 0 0 1 (gapFrom u a R) b μ) S := by
  unfold lineMatrix
  have hprod (r : ↥u.photons → Fin 4) :
      DualDiffAt (fun R : Propagators u =>
        (List.ofFn fun i : Fin u.sites.length =>
          let g := match u.sites.get i with
            | none => μ
            | some l => if h : l ∈ u.photons then r ⟨l, h⟩ else μ
          let G : SeCtDual := TrivSqZeroExt.inl ((1 : ℕ → ℂ) i • gamma g)
          if i.val + 1 = u.sites.length then G else
            gapFrom u a R i (lineMomentum u 0 0 i) (transferCoeff u i) b * G).reverse.prod) S := by
    let G (i : Fin u.sites.length) : SeCtDual := TrivSqZeroExt.inl ((1 : ℕ → ℂ) i •
      gamma (match u.sites.get i with
        | none => μ
        | some l => if h : l ∈ u.photons then r ⟨l, h⟩ else μ))
    let L (i : Fin u.sites.length) (R : Propagators u) : SeCtDual :=
      if i.val + 1 = u.sites.length then G i else
        gapFrom u a R i (lineMomentum u 0 0 i) (transferCoeff u i) b * G i
    change DualDiffAt (fun R => (List.ofFn (fun i => L i R)).reverse.prod) S
    have hmap (R : Propagators u) :
        (List.ofFn L).reverse.map (· R) = (List.ofFn fun i => L i R).reverse := by
      simp [List.map_reverse, List.map_ofFn, Function.comp_def]
    simp only [← hmap]
    apply DualDiffAt.listProd
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hf)
    by_cases hi : i.val + 1 = u.sites.length
    · simpa only [L, hi, ite_true] using DualDiffAt.const (G i) S
    · have hgap := dualDiffAt_gapFrom u a S i (lineMomentum u 0 0 i) (transferCoeff u i) b
      simpa only [L, hi, ite_false] using hgap.mul (DualDiffAt.const (G i) S)
  constructor
  · simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_smul]
    exact DifferentiableAt.fun_sum fun r _ => (hprod r).1.fun_const_smul _
  · simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul]
    exact DifferentiableAt.fun_sum fun r _ => (hprod r).2.fun_const_smul _

/-- The finite spin projection is complex differentiable on its matrix inputs. -/
private theorem differentiable_spinFrom (q : Projection) (u : PlacedWord) (a : u.Insertions) :
    Differentiable ℂ (spinFrom q u a) := by
  intro S
  have hmat := dualDiffAt_matrixFrom u a S
  have htrace (C : SeSpinMatrix) (f : Propagators u → SeSpinMatrix)
      (hf : DifferentiableAt ℂ f S) : DifferentiableAt ℂ (fun R => Matrix.trace (C * f R)) S :=
    (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 4) ℂ ℂ)).differentiableAt.comp S
      (hf.const_mul C)
  unfold spinFrom projection
  split_ifs
  · simp only [seCovPauliValue, div_eq_mul_inv]
    apply DifferentiableAt.mul_const
    apply DifferentiableAt.fun_sub
    swap
    · apply DifferentiableAt.const_mul
      exact DifferentiableAt.fun_sum fun μ _ => htrace _ _ (hmat 0 μ).1
    refine DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun μ _ => ?_
    exact (htrace _ _ (hmat b μ).2).fun_add ((htrace _ _ (hmat 0 μ).1).const_mul _)
  · simp only [div_eq_mul_inv]
    exact (htrace _ _ (hmat 0 0).1).mul_const _

end DualCalculus

/-- The electron denominator is a quadratic polynomial of the momentum. -/
private theorem differentiable_dot_square :
    Differentiable ℂ (fun p : Reference.ComplexMomentum => dotV p p) := by
  simp only [dot_square, Fin.sum_univ_three]
  fun_prop

private theorem electron_eq :
    electron = fun p => (dotV p p + 1)⁻¹ • (1 - slashCLM p) := by
  funext p
  rw [electron, sdUnitNumerator, slashCLM_apply]

/-- A propagator is complex differentiable where its denominator is nonzero. -/
private theorem differentiableAt_electron (p : Reference.ComplexMomentum) (hp : dotV p p + 1 ≠ 0) :
    DifferentiableAt ℂ electron p := by
  simp only [electron_eq]
  exact (((differentiable_dot_square p).add_const 1).inv hp).fun_smul
    (slashCLM.differentiableAt.const_sub 1)

private theorem measurable_electron : Measurable electron := by
  simp only [electron_eq]
  exact (differentiable_dot_square.continuous.measurable.add_const 1).inv.smul
    (slashCLM.continuous.measurable.const_sub 1)

/-- Each routed momentum is affine in the full complex photon momenta. -/
private theorem differentiable_mom (u : PlacedWord) (z : ℝ) (i : ℕ) :
    Differentiable ℂ (fun ξ : Photon → Reference.ComplexMomentum => lineMomentum u z ξ i) := by
  intro ξ
  unfold lineMomentum
  apply DifferentiableAt.const_sub
  refine DifferentiableAt.fun_sum fun l _ => ?_
  split_ifs
  · exact (ContinuousLinearMap.proj (R := ℂ) (l : Photon) :
      (Photon → Reference.ComplexMomentum) →L[ℂ] Reference.ComplexMomentum).differentiableAt
  · exact differentiableAt_const _

/-- The Gaussian factor of the photons at given momenta. -/
private def heatFrom (u : PlacedWord) (t : Times) (ξ : Photon → Reference.ComplexMomentum) : ℂ :=
  (∏ i : ↥u.photons, (t i : ℂ) / (Real.pi : ℂ) ^ 2) *
    Complex.exp (∑ i : ↥u.photons, -(t i : ℂ) * dotV (ξ i) (ξ i))

/-- At fixed Schwinger parameters the Gaussian factor is entire in the photon momenta. -/
private theorem differentiable_heatFrom (u : PlacedWord) (t : Times) :
    Differentiable ℂ (heatFrom u t) := by
  intro ξ
  unfold heatFrom
  apply DifferentiableAt.const_mul
  refine Complex.differentiable_exp.differentiableAt.comp ξ (DifferentiableAt.fun_sum fun i _ => ?_)
  have h := (differentiable_dot_square (ξ i)).comp ξ
    (ContinuousLinearMap.proj (R := ℂ) (i : Photon) : (Photon →
        Reference.ComplexMomentum) →L[ℂ] Reference.ComplexMomentum).differentiableAt
  exact h.const_mul _

/-- The integrand at fixed Schwinger parameters. -/
private def fixedTime (q : Projection) (u : PlacedWord) (a : u.Insertions) (z : ℝ) (t : Times) (ξ :
    Photon → Reference.ComplexMomentum) : ℂ :=
  heatFrom u t ξ * spinFrom q u a (propagators u z ξ)

/-- The full fixed-time integrand is holomorphic wherever the electron denominators are nonzero. -/
private theorem differentiableAt_fixedTime (q : Projection) (u : PlacedWord) (a :
    u.Insertions) (z : ℝ) (t : Times)
    (ξ : Photon → Reference.ComplexMomentum) (h : ∀ i : ℕ, i + 1 < u.sites.length →
      dotV (lineMomentum u z ξ i) (lineMomentum u z ξ i) + 1 ≠ 0) :
    DifferentiableAt ℂ (fixedTime q u a z t) ξ := by
  have hp : DifferentiableAt ℂ (propagators u z) ξ := by
    refine differentiableAt_pi.2 fun i => ?_
    by_cases hi : i.val + 1 < u.sites.length
    · simp only [propagators, ite_eq_left hi]
      exact (differentiableAt_electron _ (h i hi)).comp ξ (differentiable_mom u z i ξ)
    · simp only [propagators, ite_eq_right hi]
      exact differentiableAt_const _
  exact (differentiable_heatFrom u t ξ).mul ((differentiable_spinFrom q u a _).comp ξ hp)

/-- Measurability holds on the full momentum space with Lean's total inverse. -/
private theorem measurable_fixedTime (q : Projection) (u : PlacedWord) (a : u.Insertions) (z :
    ℝ) (t : Times) :
    Measurable (fixedTime q u a z t) := by
  have hp : Measurable (propagators u z) := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i.val + 1 < u.sites.length
    · simp only [propagators, ite_eq_left hi]
      exact measurable_electron.comp (differentiable_mom u z i).continuous.measurable
    · simp only [propagators, ite_eq_right hi]
      exact measurable_const
  have : SecondCountableTopology SeSpinMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 4 → Fin 4 → ℂ))
  exact (differentiable_heatFrom u t).continuous.measurable.mul
    ((differentiable_spinFrom q u a).continuous.measurable.comp hp)

/-- A momentum with the energy component on the shifted contour. -/
private def incomingC (w : ℂ) (v : Fin 4 → ℝ) : Reference.ComplexMomentum :=
  fun μ => if μ = 0 then w + Complex.I * v μ else v μ

/-- The photon momenta on the shifted contour. -/
private def movedC (u : PlacedWord) (w : ℂ) (x : Reference.PhotonMomenta u.w) (i : Photon) :
    Reference.ComplexMomentum :=
  if hi : i ∈ u.photons then incomingC w (x ⟨i, hi⟩) else 0

/-- The change of variables that shifts the energies. -/
private def energyTranslation (u : PlacedWord) (r : ℝ) : Reference.PhotonMomenta u.w :=
  fun _ μ => if μ = 0 then r else 0

/-- The integrand at fixed Schwinger parameters on the shifted contour. -/
private def contourValue (q : Projection) (u : PlacedWord) (a : u.Insertions) (z : ℝ) (t : Times)
    (w : ℂ) (x : Reference.PhotonMomenta u.w) : ℂ :=
  fixedTime q u a z t (movedC u w x)

/-- An imaginary change of the common shift is a real translation of the energies. -/
private theorem movedC_eq_moved (u : PlacedWord) (w : ℂ) (x : Reference.PhotonMomenta u.w) :
    movedC u w x = shiftedMomenta u.w w.re (x + energyTranslation u w.im) := by
  funext i μ
  by_cases hi : i ∈ u.photons
  · have hi' : i ∈ u.w.toFinset := hi
    simp only [movedC, shiftedMomenta, dite_eq_left hi, dite_eq_left hi', incomingC, shiftedBy]
    by_cases hμ : μ = 0
    · subst μ
      simp only [ite_true, Pi.add_apply, energyTranslation, Complex.ofReal_add]
      calc
        w + Complex.I * (x ⟨i, hi⟩ 0 : ℂ) =
            ((w.re : ℂ) + (w.im : ℂ) * Complex.I) + Complex.I * (x ⟨i, hi⟩ 0 : ℂ) := by
              rw [Complex.re_add_im]
        _ = _ := by ring
    · simp [hμ, energyTranslation]
  · have hi' : i ∉ u.w.toFinset := hi
    simp [movedC, shiftedMomenta, hi, hi']

private theorem moved_tag (u : PlacedWord) (b : ℝ) (x : Reference.PhotonMomenta u.w) (i :
    ↥u.photons) :
    shiftedMomenta u.w b x i = shiftedBy b (x i) :=
  dite_eq_left i.property

/-- On every vertical line the complex integrand is the translated real integrand. -/
private theorem contourValue_eq (q : Projection) (u : PlacedWord) (a : u.Insertions) (z : ℝ) (t :
    Times)
    (w : ℂ) (x : Reference.PhotonMomenta u.w) :
    contourValue q u a z t w x =
      heatWeight u t w.re (x + energyTranslation u w.im) * spinFactor q u a z w.re (x +
          energyTranslation u w.im) := by
  simp only [contourValue, fixedTime, movedC_eq_moved, spinFrom_propagators, spinFactor, heatFrom,
    Complex.exp_sum, ← Finset.prod_mul_distrib, heatWeight, moved_tag]

private theorem energyTranslation_zero (u : PlacedWord) : energyTranslation u 0 = 0 := by
  ext i μ
  simp [energyTranslation]

private theorem contourValue_ofReal (q : Projection) (u : PlacedWord) (a : u.Insertions) (z :
    ℝ) (t : Times)
    (b : ℝ) (x : Reference.PhotonMomenta u.w) :
    contourValue q u a z t (b : ℂ) x = heatWeight u t b x * spinFactor q u a z b x := by
  simp only [contourValue_eq, Complex.ofReal_re, Complex.ofReal_im, energyTranslation_zero,
      add_zero]

/-- Joint measurability for Fubini along the four contour edges. -/
private theorem measurable_contourValue (q : Projection) (u : PlacedWord) (a : u.Insertions) (z :
    ℝ) (t : Times) :
    Measurable fun p : ℂ × Reference.PhotonMomenta u.w => contourValue q u a z t p.1 p.2 := by
  apply (measurable_fixedTime q u a z t).comp
  refine (continuous_pi fun i => continuous_pi fun μ => ?_).measurable
  by_cases hi : i ∈ u.photons
  · by_cases hμ : μ = 0 <;> simp [movedC, incomingC, hi, hμ] <;> fun_prop
  · simp only [movedC, dite_eq_right hi, Pi.zero_apply]
    exact continuous_const

/-- The integrand is differentiable in the common complex shift where the denominators do not
vanish. -/
private theorem differentiableAt_contourValue (q : Projection) (u : PlacedWord) (a :
    u.Insertions) (z : ℝ) (t : Times)
    (w : ℂ) (x : Reference.PhotonMomenta u.w)
    (h : ∀ i : ℕ, i + 1 < u.sites.length →
      dotV (lineMomentum u z (shiftedMomenta u.w w.re (x + energyTranslation u w.im)) i)
        (lineMomentum u z (shiftedMomenta u.w w.re (x + energyTranslation u w.im)) i) + 1 ≠ 0) :
    DifferentiableAt ℂ (fun w' => contourValue q u a z t w' x) w := by
  have hmove : DifferentiableAt ℂ (fun w' => movedC u w' x) w := by
    refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun μ => ?_
    by_cases hi : i ∈ u.photons
    · by_cases hμ : μ = 0 <;> simp [movedC, incomingC, hi, hμ]
    · simp [movedC, hi]
  exact (differentiableAt_fixedTime q u a z t (movedC u w x) (by rwa [movedC_eq_moved])).comp w
      hmove

/-- On a real contour the real part of the Minkowski square is a sum of Euclidean squares minus the
squared temporal offset. -/
private theorem incoming_dot_re (b : ℝ) (v : Fin 4 → ℝ) :
    (dotV (shiftedBy b v) (shiftedBy b v)).re = (∑ μ, v μ ^ 2) - b ^ 2 := by
  rw [dot_square, Fin.sum_univ_three, Fin.sum_univ_four]
  simp [shiftedBy, pow_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem incoming_den_re (b : ℝ) (v : Fin 4 → ℝ) :
    (dotV (shiftedBy b v) (shiftedBy b v) + 1).re =
      1 - b ^ 2 + ∑ μ, v μ ^ 2 := by
  rw [Complex.add_re, incoming_dot_re, Complex.one_re]
  ring

/-- The photons over the line `j`. -/
private def active_aux (u : PlacedWord) (i : ℕ) : Finset ↥u.w.toFinset :=
  Finset.univ.filter fun l => (u.sites.take (i + 1)).count (some l.val) = 1

/-- Routing preserves the form of the Wick-rotated momentum. -/
private theorem mom_eq_incoming (u : PlacedWord) (z b : ℝ) (x : Reference.PhotonMomenta u.w) (i :
    ℕ) :
    lineMomentum u z (shiftedMomenta u.w b x) i =
      shiftedBy (z - ∑ _l ∈ active_aux u i, b) (fun μ => -(∑ l ∈ active_aux u i, x l μ)) := by
  unfold lineMomentum
  rw [← Finset.sum_filter]
  change Pi.single (0 : Fin 4) (z : ℂ) - (∑ l ∈ active_aux u i, shiftedMomenta u.w b x l) = _
  have hm (l : ↥u.w.toFinset) : shiftedMomenta u.w b x l = shiftedBy b (x l) :=
    dite_eq_left l.property
  funext μ
  simp only [Pi.sub_apply, Finset.sum_apply, hm, shiftedBy]
  by_cases hμ : μ = 0
  · subst μ
    simp only [Pi.single_eq_same, ite_true, Complex.ofReal_sub, Complex.ofReal_neg,
        Complex.ofReal_sum,
      Finset.sum_add_distrib, mul_neg, Finset.mul_sum]
    ring
  · simp [hμ, Complex.ofReal_sum]

/-- A positive lower bound at zero Euclidean momentum gives a uniform bound for the
undifferentiated propagator at every Euclidean momentum. -/
private theorem norm_electron_le {d b M : ℝ} (hd : 0 < d) (hb : d ≤ 1 - b ^ 2)
    (hM : 0 ≤ M) (hslash : ∀ p : Reference.ComplexMomentum, ‖slashCLM p‖ ≤ M * ‖p‖)
    (v : Fin 4 → ℝ) :
    ‖electron (shiftedBy b v)‖ ≤ d⁻¹ + M * (1 + 2 / d) := by
  let p := shiftedBy b v
  let D := dotV p p + 1
  let Q : ℝ := ∑ μ, v μ ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : d + Q ≤ ‖D‖ := calc
    d + Q ≤ D.re := by rw [show D.re = 1 - b ^ 2 + Q from incoming_den_re b v]; linarith
    _ ≤ ‖D‖ := Complex.re_le_norm D
  have hdD : d ≤ ‖D‖ := by linarith
  have hDpos : 0 < ‖D‖ := hd.trans_le hdD
  have hbin : |b| ≤ 1 := by
    by_contra! h
    nlinarith [sq_abs b, sq_nonneg (|b| - 1)]
  have hp : ‖p‖ ≤ 2 + Q := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun μ => ?_
    have hμ : |v μ| ≤ 1 + (v μ) ^ 2 := by
      nlinarith [sq_abs (v μ), sq_nonneg (|v μ| - 1), abs_nonneg (v μ)]
    have hsum : (v μ) ^ 2 ≤ Q :=
      Finset.single_le_sum (fun ν _ => sq_nonneg (v ν)) (Finset.mem_univ μ)
    have hn : ‖p μ‖ ≤ 1 + |v μ| := by
      by_cases hm : μ = 0
      · subst μ
        have ht := norm_add_le (b : ℂ) (Complex.I * (v 0 : ℂ))
        simpa [p, shiftedBy, Complex.norm_real, Real.norm_eq_abs, norm_mul] using
          ht.trans (by simpa [Complex.norm_real, Real.norm_eq_abs, norm_mul] using
            add_le_add_right hbin (|v 0|))
      · simp [p, shiftedBy, hm, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hscaled : 2 ≤ (2 / d) * ‖D‖ := calc
    2 = (2 / d) * d := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hdD (by positivity)
  have hnormalized : ‖D⁻¹ • p‖ ≤ 1 + 2 / d := by
    rw [norm_smul, norm_inv, ← div_eq_inv_mul]
    apply (div_le_iff₀ hDpos).2
    rw [add_mul, one_mul]
    linarith
  have hinv : ‖D⁻¹‖ ≤ d⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hd hdD
  change ‖electron p‖ ≤ _
  rw [electron_eq]
  change ‖D⁻¹ • (1 - slashCLM p)‖ ≤ _
  rw [smul_sub, ← map_smul]
  exact (norm_sub_le _ _).trans (add_le_add
      (by simpa only [norm_smul, norm_one, mul_one] using hinv)
    ((hslash _).trans (mul_le_mul_of_nonneg_left hnormalized hM)))

/-- The spin polynomial is bounded when the electron denominators have a uniform positive real part
on the contours. -/
private theorem exists_spin_bound (q : Projection) (u : PlacedWord) (a : u.Insertions) (z : ℝ)
    {lo hi d : ℝ} (hd : 0 < d)
    (hden : ∀ b ∈ Icc lo hi, ∀ (x : Reference.PhotonMomenta u.w) (i : ℕ), i + 1 < u.sites.length →
      d ≤ (dotV (lineMomentum u z (shiftedMomenta u.w b x) i) (lineMomentum u z (shiftedMomenta u.w
          b x) i) + 1).re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc lo hi, ∀ x, ‖spinFactor q u a z b x‖ ≤ C := by
  obtain ⟨M, hM, hslash⟩ := slashCLM.bound
  let R : ℝ := d⁻¹ + M * (1 + 2 / d)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Propagators u) R).exists_bound_of_continuousOn
    (differentiable_spinFrom q u a).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun b hb x => ?_⟩
  have hp : ‖propagators u z (shiftedMomenta u.w b x)‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
    by_cases hi : i.val + 1 < u.sites.length
    · have hz := hden b hb 0 i hi
      simp only [mom_eq_incoming, incoming_den_re, Pi.zero_apply, Finset.sum_const_zero,
        neg_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hz
      simpa only [propagators, ite_eq_left hi, mom_eq_incoming, R] using
        norm_electron_le hd hz hM.le hslash (fun μ => -(∑ l ∈ active_aux u i, x l μ))
    · simpa only [propagators, ite_eq_right hi, norm_zero] using hR
  have hball : propagators u z (shiftedMomenta u.w b x) ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp
  simpa only [spinFrom_propagators, spinFactor] using (hC _ hball).trans (le_max_left C 0)

/-- A Gaussian bound of the integrand. -/
private def gaussianEnvelope (u : PlacedWord) (t : Times) (x : Reference.PhotonMomenta u.w) : ℝ :=
  ∏ i : ↥u.w.toFinset, (t i / Real.pi ^ 2 * Real.exp (2 * t i)) *
    ∏ μ : Fin 4, Real.exp (-(t i / 2) * (x i μ) ^ 2)

/-- The envelope is a finite product of one-dimensional integrable Gaussians. -/
private theorem integrable_gaussianEnvelope (u : PlacedWord) (t : Times) (ht : ∀ i : Photon,
    0 < t i) :
    Integrable (gaussianEnvelope u t) := by
  let factor (i : ↥u.w.toFinset) (v : Fin 4 → ℝ) :=
    (t i / Real.pi ^ 2 * Real.exp (2 * t i)) * ∏ μ : Fin 4, Real.exp (-(t i / 2) * (v μ) ^ 2)
  change Integrable (fun x : Reference.PhotonMomenta u.w => ∏ i, factor i (x i))
  rw [volume_pi]
  refine Integrable.fintype_prod (f := factor) fun i => ?_
  have h : Integrable (fun v : Fin 4 → ℝ => ∏ μ : Fin 4, Real.exp (-(t i / 2) * (v μ) ^ 2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun (_ : Fin 4) (r : ℝ) => Real.exp (-(t i / 2) * r ^ 2))
      fun _ => integrable_exp_neg_mul_sq (half_pos (ht i))
  exact h.const_mul _

/-- The quadratic weight after a bounded energy translation still controls half of the original
squared Euclidean momentum. -/
private theorem translated_squares_le (u : PlacedWord) (x : Reference.PhotonMomenta u.w) (i :
    ↥u.w.toFinset) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    (∑ μ, x i μ ^ 2) / 2 - 1 ≤ ∑ μ, ((x + energyTranslation u r) i μ) ^ 2 := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2, mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  rw [Fin.sum_univ_succ (f := fun μ : Fin 4 => x i μ ^ 2),
    Fin.sum_univ_succ (f := fun μ : Fin 4 => ((x + energyTranslation u r) i μ) ^ 2)]
  simp only [Pi.add_apply, energyTranslation, ite_true, Fin.succ_ne_zero, ite_false, add_zero]
  have hsp : 0 ≤ ∑ μ : Fin 3, x i μ.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [sq_nonneg (x i 0 + 2 * r)]

/-- A single Gaussian factor has the required uniform envelope. -/
private theorem heat_factor_bound (u : PlacedWord) (t : Times) (ht : ∀ i : Photon, 0 < t i)
    (x : Reference.PhotonMomenta u.w) (i : ↥u.w.toFinset) {b r : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hr :
        r ∈ Icc (0 : ℝ) 1) :
    ‖((t i : ℂ) / (Real.pi : ℂ)^2) *
      Complex.exp (-(t i : ℂ) * dotV (shiftedBy b ((x + energyTranslation u r) i))
        (shiftedBy b ((x + energyTranslation u r) i)))‖ ≤
      (t i / Real.pi ^ 2 * Real.exp (2 * t i)) *
        ∏ μ : Fin 4, Real.exp (-(t i / 2) * (x i μ) ^ 2) := by
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (ht i), abs_of_pos Real.pi_pos, Complex.norm_exp, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (ht i).le (sq_nonneg _))
  rw [← Real.exp_sum, ← Real.exp_add, ← Complex.ofReal_neg, Complex.re_ofReal_mul, incoming_dot_re]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2, mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]
  have h := mul_le_mul_of_nonneg_left (translated_squares_le u x i hr) (ht i).le
  have hb' := mul_le_mul_of_nonneg_left hb2 (ht i).le
  linarith

/-- Multiplying the factorwise estimates gives a bound throughout the rectangle. -/
private theorem norm_heat_le (u : PlacedWord) (t : Times) (ht : ∀ i : Photon, 0 < t i)
    {b r : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (x : Reference.PhotonMomenta u.w) :
    ‖heatWeight u t b (x + energyTranslation u r)‖ ≤ gaussianEnvelope u t x := by
  rw [heatWeight, gaussianEnvelope, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => heat_factor_bound u t ht x i hb
      hr)

section Rectangle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- An integrable bound on a finite edge permits swapping the edge integral and the integral over
the real loop variables. -/
private theorem integrate_edge (F : ℂ → X → ℂ) {g : X → ℝ}
    (hm : Measurable fun p : ℂ × X => F p.1 p.2) (hg : Integrable g μ)
    {l r : ℝ} (hlr : l ≤ r) {c : ℝ → ℂ} (hc : Continuous c)
    (hb : ∀ y ∈ Icc l r, ∀ x, ‖F (c y) x‖ ≤ g x) :
    Integrable (fun x => ∫ y in l..r, F (c y) x) μ ∧
      (∫ y in l..r, ∫ x, F (c y) x ∂μ) = ∫ x, (∫ y in l..r, F (c y) x) ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc l r)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hbound : Integrable (fun p : ℝ × X => g p.2) (ν.prod μ) := by
    simpa only [one_mul] using (integrable_const (μ := ν) (1 : ℝ)).mul_prod hg
  have hm' : Measurable fun p : ℝ × X => F (c p.1) p.2 :=
    hm.comp ((hc.measurable.comp measurable_fst).prodMk measurable_snd)
  have hmem : ∀ᵐ p ∂ν.prod μ, p.1 ∈ Ioc l r := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ hy =>
      ae_of_all _ fun _ => hy
  have hF := hbound.mono' hm'.aestronglyMeasurable (hmem.mono fun p hp => hb p.1
      (Ioc_subset_Icc_self hp) p.2)
  refine ⟨?_, intervalIntegral_integral_swap (f := fun y x => F (c y) x) ?_⟩
  · simpa only [intervalIntegral.integral_of_le hlr] using hF.integral_prod_right
  · rw [uIoc_of_le hlr]
    exact hF

/-- Cauchy's theorem on a rectangle with imaginary coordinates 0 and 1. Translation invariance
cancels the horizontal integrals and makes each vertical integral equal to its value at imaginary
coordinate zero. -/
private theorem rectangle_integral_eq (F : ℂ → X → ℂ) {g : X → ℝ}
    {l r : ℝ} (hlr : l ≤ r)
    (hm : Measurable fun p : ℂ × X => F p.1 p.2) (hg : Integrable g μ)
    (hb : ∀ w : ℂ, w.re ∈ Icc l r → w.im ∈ Icc (0 : ℝ) 1 → ∀ x, ‖F w x‖ ≤ g x)
    (hd : ∀ x w, w.re ∈ Icc l r → DifferentiableAt ℂ (fun w' => F w' x) w)
    (htrans : ∀ w : ℂ, (∫ x, F w x ∂μ) = ∫ x, F (w.re : ℂ) x ∂μ) :
    (∫ x, F (r : ℂ) x ∂μ) = ∫ x, F (l : ℂ) x ∂μ := by
  let bottom (x : X) := ∫ y in l..r, F (y : ℂ) x
  let top (x : X) := ∫ y in l..r, F ((y : ℂ) + Complex.I) x
  let right (x : X) := ∫ y in (0 : ℝ)..1, F ((r : ℂ) + (y : ℂ) * Complex.I) x
  let left (x : X) := ∫ y in (0 : ℝ)..1, F ((l : ℂ) + (y : ℂ) * Complex.I) x
  have hleft : l ∈ Icc l r := ⟨le_rfl, hlr⟩
  have hright : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  obtain ⟨hB, hBi⟩ := integrate_edge F hm hg hlr Complex.continuous_ofReal
    fun y hy => hb (y : ℂ) (by simpa using hy) (by simp)
  obtain ⟨hT, hTi⟩ := integrate_edge F hm hg hlr (c := fun y => (y : ℂ) + Complex.I)
    (by fun_prop) fun y hy => hb _ (by simpa using hy) (by simp)
  obtain ⟨hR, hRi⟩ := integrate_edge F hm hg (zero_le_one : (0 : ℝ) ≤ 1)
    (c := fun y => (r : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
    fun y hy => hb _ (by simpa using hright) (by simpa using hy)
  obtain ⟨hL, hLi⟩ := integrate_edge F hm hg (zero_le_one : (0 : ℝ) ≤ 1)
    (c := fun y => (l : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
    fun y hy => hb _ (by simpa using hleft) (by simpa using hy)
  have hboundary (x : X) :
      bottom x - top x + Complex.I * right x - Complex.I * left x = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun w => F w x)
      (l : ℂ) ((r : ℂ) + Complex.I) (fun w hw =>
        (hd x w (by simpa [uIcc_of_le hlr] using (Complex.mem_reProdIm.mp
            hw).1)).differentiableWithinAt)
    simpa only [bottom, top, right, left, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, add_zero, zero_add, Complex.ofReal_zero,
      Complex.ofReal_one, zero_mul, one_mul, smul_eq_mul] using h
  have h :
      (∫ x, bottom x ∂μ) - (∫ x, top x ∂μ) +
        Complex.I * (∫ x, right x ∂μ) - Complex.I * (∫ x, left x ∂μ) = 0 := by
    have hiR : Integrable (fun x => Complex.I * right x) μ := hR.const_mul _
    have hiL : Integrable (fun x => Complex.I * left x) μ := hL.const_mul _
    calc
      _ = ∫ x, (bottom x - top x + Complex.I * right x - Complex.I * left x) ∂μ := by
        rw [integral_sub (f := fun x => bottom x - top x + Complex.I * right x)
          ((hB.sub hT).add hiR) hiL]
        rw [integral_add (f := fun x => bottom x - top x) (hB.sub hT) hiR,
          integral_sub (f := bottom) (g := top) hB hT, integral_const_mul, integral_const_mul]
      _ = 0 := by simp only [hboundary, integral_zero]
  change (∫ x, (∫ y in l..r, F (y : ℂ) x) ∂μ) -
    (∫ x, (∫ y in l..r, F ((y : ℂ) + Complex.I) x) ∂μ) +
    Complex.I * (∫ x, (∫ y in (0 : ℝ)..1, F ((r : ℂ) + (y : ℂ) * Complex.I) x) ∂μ) -
    Complex.I * (∫ x, (∫ y in (0 : ℝ)..1, F ((l : ℂ) + (y : ℂ) * Complex.I) x) ∂μ) = 0 at h
  rw [← hBi, ← hTi, ← hRi, ← hLi] at h
  have ht : (∫ y in l..r, ∫ x, F ((y : ℂ) + Complex.I) x ∂μ) =
      ∫ y in l..r, ∫ x, F (y : ℂ) x ∂μ := by
    apply intervalIntegral.integral_congr
    intro y _
    simpa using htrans ((y : ℂ) + Complex.I)
  have hv (b : ℝ) : (∫ y in (0 : ℝ)..1, ∫ x, F ((b : ℂ) + (y : ℂ) * Complex.I) x ∂μ) =
      ∫ x, F (b : ℂ) x ∂μ := by
    calc
      _ = ∫ _y in (0 : ℝ)..1, ∫ x, F (b : ℂ) x ∂μ := by
        apply intervalIntegral.integral_congr
        intro y _
        simpa using htrans ((b : ℂ) + (y : ℂ) * Complex.I)
      _ = _ := by simp
  rw [ht, hv r, hv l, sub_self, zero_add] at h
  exact mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp h)

end Rectangle

/-- Change of the contour at fixed Schwinger parameters: the momentum integral is absolutely
convergent and the same for all shifts from `contourShift` to `1/16`; from the statements it
depends on. -/
theorem integral_eq_integral_contourShift_of : ContourShiftBounds → HalfShiftLeReDenominator →
    IntegralEqIntegralContourShift := by
  intro h01 h02 P hP q u hu a _ha z hz t ht b hb
  have hβ := (h01 P hP).1
  have htpos (i : Photon) : 0 < t i := ht i (mem_univ i)
  have hden (c : ℝ) (hc : c ∈ Icc (contourShift P) (1 / 16 : ℝ))
      (x : Reference.PhotonMomenta u.w) (i : ℕ) (hi : i + 1 < u.sites.length) :
      contourShift P / 2 ≤ (dotV (lineMomentum u z (shiftedMomenta u.w c x) i) (lineMomentum u z
          (shiftedMomenta u.w c x) i) + 1).re := by
    have hmid : contourShift P / 2 ≤ c / 2 := by linarith [hc.1]
    exact hmid.trans (h02 q u hu c z (hβ.trans_le hc.1) hc.2 (hz.1.trans_le hmid) x i hi)
  obtain ⟨C, hC, hspin⟩ := exists_spin_bound q u a z (half_pos hβ) hden
  let F := contourValue q u a z t
  let g (x : Reference.PhotonMomenta u.w) := gaussianEnvelope u t x * C
  have hg : Integrable g := (integrable_gaussianEnvelope u t htpos).mul_const C
  have hm : Measurable fun p : ℂ × Reference.PhotonMomenta u.w => F p.1 p.2 :=
      measurable_contourValue q u a z t
  have hbound (w : ℂ) (hw : w.re ∈ Icc (contourShift P) b) (hw' : w.im ∈ Icc (0 : ℝ) 1) (x :
      Reference.PhotonMomenta u.w) :
      ‖F w x‖ ≤ g x := by
    have hwb : w.re ∈ Icc (contourShift P) (1 / 16 : ℝ) := ⟨hw.1, hw.2.trans hb.2⟩
    have hheat := norm_heat_le u t htpos
      ⟨hβ.le.trans hwb.1, hwb.2.trans (by norm_num)⟩ hw' x
    simp only [F, contourValue_eq, norm_mul, g]
    exact mul_le_mul hheat (hspin w.re hwb _) (norm_nonneg _) ((norm_nonneg _).trans hheat)
  have hdiff (x : Reference.PhotonMomenta u.w) (w : ℂ) (hw : w.re ∈ Icc (contourShift P) b) :
      DifferentiableAt ℂ (fun w' => F w' x) w := by
    apply differentiableAt_contourValue
    intro i hi hzero
    have hd := hden w.re ⟨hw.1, hw.2.trans hb.2⟩ (x + energyTranslation u w.im) i hi
    rw [hzero, Complex.zero_re] at hd
    exact (not_le_of_gt (half_pos hβ)) hd
  have htrans (w : ℂ) : (∫ x, F w x) = ∫ x, F (w.re : ℂ) x := by
    simp only [F, contourValue_ofReal]
    simp only [contourValue_eq]
    exact integral_add_right_eq_self (fun x => heatWeight u t w.re x * spinFactor q u a z w.re x)
      (energyTranslation u w.im)
  have hInt : Integrable (F (b : ℂ)) :=
    hg.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (hbound (b : ℂ) (by exact ⟨hb.1, le_rfl⟩) (by exact ⟨le_rfl, zero_le_one⟩)))
  have hEq := rectangle_integral_eq F hb.1 hm hg hbound hdiff htrans
  refine ⟨hInt.congr (ae_of_all _ (contourValue_ofReal q u a z t b)), ?_⟩
  simpa only [F, contourValue_ofReal] using hEq

end

end

end QED.FourLoop.GroupV.Link
