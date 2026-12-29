/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.Eigenvalue
public import QED.FourLoop.GroupV.SoftLimit.Reflections
public import QED.FourLoop.GroupV.SoftLimit.Rotation

/-!
# The equations of the mass shell

`GammaRep.isOnShellAt`: the mass subtraction cancels the self-energies between the projectors
`LineAlgebra.shellProj`, at zero external momentum and to first order in the transfer. It also shows
that the part of a vertex that belongs to the gauge transformations and to the magnetic moment
vanishes between the projectors.

* At zero external momentum a self-energy is `α + β γ₀` (`GammaRep.closedWordIntegral_eq_of_rest`),
  and its value on the mass shell is minus the mass (`GammaRep.shellValue_properSelfEnergy`).
* The equations in dual numbers are the infinitesimal rotations of these equations
  (`GammaRep.closedWordIntegral_rotation`).
* `GammaRep.transverseVertex` is a rotated combination of the spatial gamma matrices, up to the
  nilpotent element of the dual numbers (`transverseVertex_eq_rotation`). An integral of a closed
  word is linear in the matrix at its external vertex, so the reflections give the last claim.
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical
open TrivSqZeroExt (inl inr)

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep ClosedWord

section RotatedEquations

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The photons at the scales `u` with the times `t` are admissible. -/
private theorem isAdmissible {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    (i : Photon) : (ScaledPhoton.mk (u i) (t i)).IsAdmissible :=
  ⟨mem_orth.mp hu.2 i, (hu.1 i).2, mem_orth.mp ht i⟩

variable (R : GammaRep D 𝔄)

/-- On the right of the projector `γ₀` is the number `i`. -/
private theorem shellProj_mul_gamma_zero :
    R.lines.shellProj * R.gamma 0 = Complex.I • R.lines.shellProj := by
  simp only [LineAlgebra.shellProj, GammaRep.lines, sub_mul, one_mul, smul_mul_assoc,
    gamma_mul_self, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg]
  abel

/-- On the left of the projector `γ₀` is the number `i`. -/
private theorem gamma_zero_mul_shellProj :
    R.gamma 0 * R.lines.shellProj = Complex.I • R.lines.shellProj := by
  simp only [LineAlgebra.shellProj, GammaRep.lines, mul_sub, mul_one, mul_smul_comm, gamma_mul_self,
    smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg]
  abel

/-- The combinations of `1` and `γ₀`. -/
private def restSpace : Submodule ℂ 𝔄 where
  carrier := {x | ∃ α β : ℂ, x = α • 1 + β • R.gamma 0}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨α, β, rfl⟩ ⟨α', β', rfl⟩
    exact ⟨α + α', β + β', by simp only [add_smul]; abel⟩
  smul_mem' := by
    rintro c _ ⟨α, β, rfl⟩
    exact ⟨c * α, c * β, by simp [smul_add, smul_smul]⟩

/-- The value of `α + β γ₀` on the mass shell. -/
private theorem shellValue_smul_one_add (hD : Even D) (α β : ℂ) :
    R.shellValue (α • 1 + β • R.gamma 0) = α + β * Complex.I := by
  have htr : R.trace R.lines.shellProj = 4 := by
    simp [LineAlgebra.shellProj, GammaRep.lines, R.trace_one, R.trace_gamma hD]
  unfold GammaRep.shellValue
  rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, gamma_zero_mul_shellProj, smul_smul,
    ← add_smul]
  simp only [map_smul, smul_eq_mul, htr]
  ring

/-- The infinitesimal rotation of the external momentum is the external momentum in dual
numbers. -/
private theorem rotationHom_external {j : Fin D} (hj : j ≠ 0) :
    rotationHom R j R.lines.external = (R.dualLines j).external := by
  change infinitesimalRotation R j R.lines.external = _
  apply TrivSqZeroExt.ext
  · simp [infinitesimalRotation_components, GammaRep.dualLines, GammaRep.lines]
  · rw [(infinitesimalRotation_components R j _).2, rotationCommutator_external R j hj]
    simp [GammaRep.dualLines]

/-- The infinitesimal rotation of the projector is the projector in dual numbers. -/
private theorem rotationHom_shellProj {j : Fin D} (hj : j ≠ 0) :
    rotationHom R j R.lines.shellProj = (R.dualLines j).shellProj := by
  simp only [LineAlgebra.shellProj, map_sub, map_one, rotationHom_external R hj]

variable [FiniteDimensional ℂ 𝔄]

/-- At zero external momentum the sum of the proper self-energies is `α + β γ₀`. -/
private theorem properSelfEnergy_mem_restSpace (hD : Even D) (t u : Times) (B : Finset Photon) :
    properSelfEnergy R.lines t u B 0 ∈ restSpace R := by
  unfold properSelfEnergy
  refine (restSpace R).sum_mem fun U _ => (restSpace R).sum_mem fun f hf => ?_
  have hw : IsIrreducibleWord U (List.ofFn f) := (Finset.mem_filter.mp hf).2
  refine (restSpace R).sum_mem fun n _ => (restSpace R).smul_mem _ ?_
  refine (restSpace R).sum_mem fun a ha => ?_
  exact (closedWordIntegral_eq_of_rest hD R t u _ _ (isClosedWord_insertUnits hw ha)).1
    (not_mem_insertUnits a).1

/-- The equations of the mass shell at zero external momentum. -/
private theorem isOnShell_lines (hD : Even D) : IsOnShell R.lines := by
  intro t ht u hu B
  obtain ⟨α, β, hab⟩ := properSelfEnergy_mem_restSpace R hD t u B
  have he := shellValue_properSelfEnergy hD R t ht u hu B
  rw [hab, shellValue_smul_one_add R hD] at he
  have hc : (α + β * Complex.I) + sideMass D t u B = 0 := by rw [he, neg_add_cancel]
  constructor
  · rw [subtractedSelfEnergy, hab]
    simp only [mul_add, mul_smul_comm, mul_one, shellProj_mul_gamma_zero, smul_smul, ← add_smul, hc,
      zero_smul]
  · rw [subtractedSelfEnergy, hab]
    simp only [add_mul, smul_mul_assoc, one_mul, gamma_zero_mul_shellProj, smul_smul, ← add_smul,
      hc, zero_smul]

/-- The infinitesimal rotation of the subtracted self-energy at zero external momentum. -/
private theorem rotationHom_subtractedSelfEnergy (hD : Even D) {j : Fin D} (hj : j ≠ 0)
    {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (B : Finset Photon) :
    rotationHom R j (subtractedSelfEnergy R.lines t u B 0) =
      subtractedSelfEnergy (R.dualLines j) t u B 0 := by
  simp only [subtractedSelfEnergy, properSelfEnergy, map_add, map_sum, map_smul, map_one]
  refine congrArg (fun x : Dual 𝔄 => x + sideMass D t u B • (1 : Dual 𝔄)) ?_
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun f hf => ?_
  have hw : IsIrreducibleWord U (List.ofFn f) := (Finset.mem_filter.mp hf).2
  refine Finset.sum_congr rfl fun n _ => congrArg (Series.pow (sideMass D t u) n (B \ U) • ·) ?_
  refine Finset.sum_congr rfl fun a ha => ?_
  have hzero : infinitesimalRotation R j 0 = 0 := (rotationHom R j).map_zero
  have h := closedWordIntegral_rotation hD R j hj t ht u hu _ _ (isClosedWord_insertUnits hw ha) 0
  rw [hzero] at h
  exact h.symm

/-- The equations of the mass shell in dual numbers. -/
private theorem isOnShell_dualLines (hD : Even D) {j : Fin D} (hj : j ≠ 0) :
    IsOnShell (R.dualLines j) := by
  intro t ht u hu B
  obtain ⟨hl, hr⟩ := isOnShell_lines R hD t ht u hu B
  constructor
  · simpa only [map_mul, map_zero, rotationHom_shellProj R hj,
      rotationHom_subtractedSelfEnergy R hD hj ht hu B] using congrArg (rotationHom R j) hl
  · simpa only [map_mul, map_zero, rotationHom_shellProj R hj,
      rotationHom_subtractedSelfEnergy R hD hj ht hu B] using congrArg (rotationHom R j) hr

end RotatedEquations

section ExternalVertex

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

omit [NormedAlgebra ℂ 𝔄] in
/-- An ordered product with one external vertex is `L * V * P`, where `V` is the matrix at this
vertex. -/
private theorem exists_prod_eq_mul_mul (l : List (𝔄 × Point 4)) (G : Point 4 → 𝔄)
    (h : (l.map Prod.snd).count Point.external = 1) :
    ∃ L P : 𝔄, ∀ V : 𝔄,
      (l.map fun x => x.1 * (if x.2 = Point.external then V else G x.2)).prod = L * V * P := by
  have hnone (xs : List (𝔄 × Point 4)) (hb : (xs.map Prod.snd).count Point.external = 0)
    (V : 𝔄) :
      (xs.map fun x => x.1 * (if x.2 = Point.external then V else G x.2)).prod =
        (xs.map fun x => x.1 * G x.2).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro x hx
    have hne : x.2 ≠ Point.external := fun he => List.count_eq_zero.mp hb
      (List.mem_map.mpr ⟨x, hx, he⟩)
    rw [ite_eq_right hne]
  have hm : Point.external ∈ l.map Prod.snd :=
    List.count_pos_iff.mp (by rw [h]; exact Nat.one_pos)
  obtain ⟨x, hx, hp⟩ := List.mem_map.mp hm
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hx
  simp [List.count_append, hp] at h
  have hpre : (pre.map Prod.snd).count Point.external = 0 := by omega
  have hpost : (post.map Prod.snd).count Point.external = 0 := by omega
  refine ⟨(pre.map fun x => x.1 * G x.2).prod * x.1,
    (post.map fun x => x.1 * G x.2).prod, fun V => ?_⟩
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hp, ite_true,
    hnone pre hpre V, hnone post hpost V, mul_assoc]

omit [NeZero D] in
/-- A closed word with one external vertex is a sum of terms `P r * V * Q r`, where `V` is the
matrix at the external vertex. -/
private theorem exists_contractedWord_eq_sum {v : List (Point 4)} (hv : v.count Point.external = 1)
    (U : Finset Photon) (S : ℕ → 𝔄) (g : Fin D → 𝔄) :
    ∃ P Q : (U → Fin D) → 𝔄, ∀ V : 𝔄,
      contractedWord U v S V (fun _ => g) = ∑ r, P r * V * Q r := by
  let G (r : U → Fin D) (V : 𝔄) : Point 4 → 𝔄
    | .photon i => if h : i ∈ U then g (r ⟨i, h⟩) else 0
    | .external => V
    | _ => 1
  let l := (List.ofFn fun k : Fin v.length =>
    (if k.val < lineCount v then S k.val else 1, v.get k)).reverse
  have h : (l.map Prod.snd).count Point.external = 1 := by
    simpa only [l, List.map_reverse, List.map_ofFn, Function.comp_def, List.ofFn_get,
      List.count_reverse] using hv
  choose P Q hPQ using fun r : U → Fin D => exists_prod_eq_mul_mul l (G r 0) h
  refine ⟨P, Q, fun V => ?_⟩
  rw [contractedWord_eq_sum_wordMatrix]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hV (p : Point 4) : (if p = Point.external then V else G r 0 p) = G r V p := by
    cases p <;> simp [G]
  rw [← hPQ r V]
  simp only [l, List.map_reverse, List.map_ofFn, Function.comp_def, hV, wordMatrix]
  rfl

/-- The integral of a closed word with one external vertex is linear in the matrix at this
vertex. -/
private def closedWordLinear [CompleteSpace 𝔄] (T : LineAlgebra D 𝔄) (hT : T.IsRegular)
    {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales) {U : Finset Photon}
    {v : List (Point 4)} (hv : IsClosedWord U v) (hp : v.count Point.external = 1) :
    𝔄 →ₗ[ℂ] 𝔄 where
  toFun := closedWordIntegral T t u U 0 v
  map_add' V W := by
    have hF := integrable_closedWord T hT t u (isAdmissible ht hu) hv
    simp only [closedWordIntegral_eq_integral]
    rw [← integral_add (hF V) (hF W)]
    refine congrArg (integral volume) (funext fun y => ?_)
    obtain ⟨P, Q, h⟩ :=
      exists_contractedWord_eq_sum hp U (fun e => T.line (gapSum u v e y)) T.gamma
    simp only [h, mul_add, add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c V := by
    simp only [closedWordIntegral_eq_integral, RingHom.id_apply]
    rw [← integral_smul]
    refine congrArg (integral volume) (funext fun y => ?_)
    obtain ⟨P, Q, h⟩ :=
      exists_contractedWord_eq_sum hp U (fun e => T.line (gapSum u v e y)) T.gamma
    simp only [h, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
    exact smul_comm _ _ _

/-- The nilpotent element of the dual numbers. -/
private def epsilon (𝔄 : Type) [NormedRing 𝔄] : Dual 𝔄 := inr (1 : 𝔄)

omit [NormedAlgebra ℂ 𝔄] in
/-- The nilpotent element times a dual number. -/
private theorem epsilon_mul (x : Dual 𝔄) : epsilon 𝔄 * x = inr x.fst := by
  apply TrivSqZeroExt.ext
  · change (0 : 𝔄) * x.fst = 0
    exact zero_mul _
  · change (0 : 𝔄) * x.snd + 1 * x.fst = x.fst
    simp

omit [NormedAlgebra ℂ 𝔄] in
/-- A dual number times the nilpotent element. -/
private theorem mul_epsilon (x : Dual 𝔄) : x * epsilon 𝔄 = inr x.fst := by
  apply TrivSqZeroExt.ext
  · change x.fst * (0 : 𝔄) = 0
    exact mul_zero _
  · change x.fst * (1 : 𝔄) + x.snd * 0 = x.fst
    simp

/-- The multiplication by the nilpotent element as a continuous linear map. -/
private def epsilonLinear : Dual 𝔄 →L[ℂ] Dual 𝔄 :=
  ({ toFun := fun x => inr x.fst
     map_add' x y := by rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.inr_add]
     map_smul' c x := by
       rw [RingHom.id_apply, TrivSqZeroExt.fst_smul, TrivSqZeroExt.inr_smul] } :
    Dual 𝔄 →ₗ[ℂ] Dual 𝔄).mkContinuous 1 fun x => by
      change ‖(inr x.fst : Dual 𝔄)‖ ≤ 1 * ‖x‖
      rw [TrivSqZeroExt.norm_inr, one_mul, TrivSqZeroExt.norm_def]
      exact le_add_of_nonneg_right (norm_nonneg _)

/-- `epsilonLinear` is the multiplication by the nilpotent element. -/
private theorem epsilonLinear_apply (x : Dual 𝔄) :
    epsilonLinear x = epsilon 𝔄 * x :=
  (epsilon_mul x).symm

/-- The nilpotent element at the external vertex may be taken out of the integral. -/
private theorem closedWordIntegral_epsilon_mul [CompleteSpace 𝔄] (T : LineAlgebra D (Dual 𝔄))
    (hT : T.IsRegular) {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales)
    {U : Finset Photon} {v : List (Point 4)} (hv : IsClosedWord U v)
    (hp : v.count Point.external = 1) (V : Dual 𝔄) :
    closedWordIntegral T t u U 0 v (epsilon 𝔄 * V) =
      epsilon 𝔄 * closedWordIntegral T t u U 0 v V := by
  simp only [closedWordIntegral_eq_integral]
  refine Eq.trans (congrArg (integral volume) (funext fun y => ?_))
    ((epsilonLinear.integral_comp_comm
      (integrable_closedWord T hT t u (isAdmissible ht hu) hv V)).trans (epsilonLinear_apply _))
  obtain ⟨P, Q, h⟩ := exists_contractedWord_eq_sum hp U (fun e => T.line (gapSum u v e y)) T.gamma
  simp only [h, map_smul, map_sum, epsilonLinear_apply]
  refine congrArg (gaussianWeight t u y • ·) (Finset.sum_congr rfl fun r _ => ?_)
  simp only [← mul_assoc, mul_epsilon (P r), epsilon_mul (P r)]

end ExternalVertex

section Transverse

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

variable (R : GammaRep D 𝔄)

/-- The combinations of the spatial gamma matrices. -/
private def spatialSpace : Submodule ℂ 𝔄 :=
  Submodule.span ℂ (R.gamma '' {l : Fin D | l ≠ 0})

/-- The spatial gamma matrices are in `spatialSpace`. -/
private theorem gamma_mem_spatialSpace {l : Fin D} (hl : l ≠ 0) : R.gamma l ∈ spatialSpace R :=
  Submodule.subset_span ⟨l, hl, rfl⟩

/-- The spatial part of `slash κ`. -/
private def spatialSlash (κ : Momentum D) : 𝔄 :=
  ∑ l ∈ Finset.univ.erase (0 : Fin D), κ l • R.gamma l

/-- The spatial part of `slash κ` is in `spatialSpace`. -/
private theorem spatialSlash_mem (κ : Momentum D) : spatialSlash R κ ∈ spatialSpace R :=
  (spatialSpace R).sum_mem fun l hl =>
    (spatialSpace R).smul_mem (κ l) (gamma_mem_spatialSpace R (Finset.ne_of_mem_erase hl))

/-- The time component and the spatial part of `slash κ`. -/
private theorem slash_eq_add_spatialSlash (κ : Momentum D) :
    R.slash κ = κ 0 • R.gamma 0 + spatialSlash R κ := by
  rw [add_comm]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin D))).symm

/-- The infinitesimal rotation of `γ_j`. -/
private theorem rotationCommutator_gamma_self {j : Fin D} (hj : j ≠ 0) :
    rotationCommutator R j (R.gamma j) = Complex.I • R.gamma 0 := by
  rw [rotationCommutator_gamma R j hj, ite_eq_right hj, ite_eq_left rfl]

/-- A gamma matrix outside of the plane of the rotation does not change. -/
private theorem rotationCommutator_gamma_of_ne {j l : Fin D} (hj : j ≠ 0) (hl : l ≠ 0)
    (hlj : l ≠ j) : rotationCommutator R j (R.gamma l) = 0 := by
  rw [rotationCommutator_gamma R j hj, ite_eq_right hl, ite_eq_right hlj]

/-- The infinitesimal rotation of the spatial part of `slash κ`. -/
private theorem rotationCommutator_spatialSlash {j : Fin D} (hj : j ≠ 0) (κ : Momentum D) :
    rotationCommutator R j (spatialSlash R κ) = κ j • (Complex.I • R.gamma 0) := by
  simp only [spatialSlash, map_sum, map_smul]
  rw [Finset.sum_eq_single_of_mem j (by simp [hj]), rotationCommutator_gamma_self R hj]
  intro l hl hlj
  rw [rotationCommutator_gamma_of_ne R hj (Finset.ne_of_mem_erase hl) hlj, smul_zero]

/-- The components of a rotated matrix plus the nilpotent element times another one. -/
private theorem rotation_add_epsilon_mul (j : Fin D) (x y : 𝔄) :
    infinitesimalRotation R j x + epsilon 𝔄 * infinitesimalRotation R j y =
      inl x + inr (rotationCommutator R j x + y) := by
  rw [epsilon_mul, (infinitesimalRotation_components R j y).1, infinitesimalRotation, add_assoc,
    ← TrivSqZeroExt.inr_add]
  rfl

/-- The transverse part of a vertex in terms of rotated combinations of the spatial gamma
matrices. -/
private theorem transverseVertex_eq_rotation {j : Fin D} (hj : j ≠ 0) (μ : Fin D) (κ : Momentum D) :
    ∃ X ∈ spatialSpace R, ∃ Y ∈ spatialSpace R,
      transverseVertex R j μ κ =
        infinitesimalRotation R j X + epsilon 𝔄 * infinitesimalRotation R j Y := by
  let P := spatialSpace R
  have hκ := spatialSlash_mem R κ
  by_cases hm : μ = 0
  · subst μ
    refine ⟨(-Complex.I) • spatialSlash R κ, P.smul_mem _ hκ, 0, P.zero_mem, ?_⟩
    have hcoef : (-Complex.I) * (κ j * Complex.I) = κ j := by
      calc
        _ = -(κ j * (Complex.I * Complex.I)) := by ring
        _ = _ := by simp [Complex.I_mul_I]
    rw [rotation_add_epsilon_mul]
    apply TrivSqZeroExt.ext
    · simp only [transverseVertex, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, ite_true, slash_eq_add_spatialSlash, smul_add, smul_smul,
        neg_smul]
      abel
    · simp only [transverseVertex, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, ite_eq_right (Ne.symm hj), sub_zero, map_smul,
        rotationCommutator_spatialSlash R hj, smul_smul, hcoef, add_zero]
  · by_cases hmj : μ = j
    · subst μ
      refine ⟨(Complex.I * κ 0) • R.gamma j, P.smul_mem _ (gamma_mem_spatialSpace R hj),
        κ j • R.gamma j - spatialSlash R κ,
        P.sub_mem (P.smul_mem _ (gamma_mem_spatialSpace R hj)) hκ, ?_⟩
      have hcoef : (Complex.I * κ 0) * Complex.I = -κ 0 := by
        calc
          _ = κ 0 * (Complex.I * Complex.I) := by ring
          _ = _ := by simp [Complex.I_mul_I]
      rw [rotation_add_epsilon_mul]
      apply TrivSqZeroExt.ext
      · simp [transverseVertex, hj]
      · simp only [transverseVertex, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
          TrivSqZeroExt.snd_inr, zero_add, ite_true, slash_eq_add_spatialSlash, map_smul,
          rotationCommutator_gamma_self R hj, smul_smul, hcoef, neg_smul]
        abel
    · refine ⟨(Complex.I * κ 0) • R.gamma μ, P.smul_mem _ (gamma_mem_spatialSpace R hm),
        κ j • R.gamma μ, P.smul_mem _ (gamma_mem_spatialSpace R hm), ?_⟩
      rw [rotation_add_epsilon_mul]
      apply TrivSqZeroExt.ext <;> simp [transverseVertex, hm, hmj, map_smul,
        rotationCommutator_gamma_of_ne R hj hm hmj]

/-- The product `γ₀ γ_l` vanishes between the projectors. -/
private theorem shellProj_mul_gamma_mul_gamma_mul_shellProj {l : Fin D} (hl : l ≠ 0) :
    R.lines.shellProj * (R.gamma 0 * R.gamma l) * R.lines.shellProj = 0 := by
  rw [← mul_assoc R.lines.shellProj (R.gamma 0), shellProj_mul_gamma_zero R, smul_mul_assoc,
    smul_mul_assoc, shellProj_mul_gamma_mul_shellProj R hl, smul_zero]

/-- The multiplication by `h` on both sides as a linear map. -/
private def sandwichLinear (h : 𝔄) : 𝔄 →ₗ[ℂ] 𝔄 where
  toFun x := h * x * h
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by
    change h * (c • x) * h = c • (h * x * h)
    rw [mul_smul_comm, smul_mul_assoc]

/-- The combinations of the spatial gamma matrices vanish between the projectors. -/
private theorem shellProj_mul_mul_shellProj_eq_zero {X : 𝔄} (hX : X ∈ spatialSpace R) :
    R.lines.shellProj * X * R.lines.shellProj = 0 := by
  have hle : spatialSpace R ≤ (sandwichLinear R.lines.shellProj).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    exact LinearMap.mem_ker.mpr (shellProj_mul_gamma_mul_shellProj R hl)
  exact LinearMap.mem_ker.mp (hle hX)

/-- If two matrices vanish between the projectors, then so do, in dual numbers, their rotations. -/
private theorem sandwich_rotation_add_epsilon_mul {j : Fin D} (hj : j ≠ 0) {X Y : 𝔄}
    (hX : R.lines.shellProj * X * R.lines.shellProj = 0)
    (hY : R.lines.shellProj * Y * R.lines.shellProj = 0) :
    (R.dualLines j).shellProj *
        (infinitesimalRotation R j X + epsilon 𝔄 * infinitesimalRotation R j Y) *
      (R.dualLines j).shellProj = 0 := by
  have hz (z : 𝔄) (h₀ : R.lines.shellProj * z * R.lines.shellProj = 0) :
      (R.dualLines j).shellProj * infinitesimalRotation R j z * (R.dualLines j).shellProj = 0 := by
    have h := congrArg (rotationHom R j) h₀
    rw [map_mul, map_mul, map_zero, rotationHom_shellProj R hj] at h
    exact h
  rw [mul_add, add_mul, hz X hX, zero_add]
  calc
    _ = epsilon 𝔄 *
      ((R.dualLines j).shellProj * infinitesimalRotation R j Y * (R.dualLines j).shellProj) := by
      simp only [← mul_assoc, mul_epsilon (R.dualLines j).shellProj,
        epsilon_mul (R.dualLines j).shellProj]
    _ = 0 := by rw [hz Y hY, mul_zero]

variable [FiniteDimensional ℂ 𝔄]

/-- A closed word with a combination of the spatial gamma matrices at the external vertex vanishes
between the projectors. -/
private theorem shellProj_mul_closedWordIntegral_mul_shellProj (hD : Even D) {t u : Times}
    (ht : t ∈ orth Photon) (hu : u ∈ unitScales) {U : Finset Photon} {v : List (Point 4)}
    (hv : IsClosedWord U v) (hp : v.count Point.external = 1) {X : 𝔄}
    (hX : X ∈ spatialSpace R) :
    R.lines.shellProj * closedWordIntegral R.lines t u U 0 v X * R.lines.shellProj = 0 := by
  have : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  let f := (sandwichLinear R.lines.shellProj).comp
    (closedWordLinear R.lines (isRegular_lines hD R).1 ht hu hv hp)
  have hle : spatialSpace R ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    have hp' : Point.external ∈ v := List.count_pos_iff.mp (by rw [hp]; exact Nat.one_pos)
    obtain ⟨α, β, hab⟩ := (closedWordIntegral_eq_of_rest hD R t u U v hv).2 l hl hp'
    apply LinearMap.mem_ker.mpr
    change R.lines.shellProj * closedWordIntegral R.lines t u U 0 v (R.gamma l) *
      R.lines.shellProj = 0
    rw [hab]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      shellProj_mul_gamma_mul_shellProj R hl, shellProj_mul_gamma_mul_gamma_mul_shellProj R hl,
      smul_zero, add_zero]
  exact LinearMap.mem_ker.mp (hle hX)

/-- The transverse part of a vertex, and each closed word with this part at the external vertex,
vanish between the projectors. -/
private theorem shellProj_mul_transverseVertex_mul_shellProj (hD : Even D) {j : Fin D} (hj : j ≠ 0)
    {t u : Times} (ht : t ∈ orth Photon) (hu : u ∈ unitScales) (μ : Fin D) (κ : Momentum D) :
    (R.dualLines j).shellProj * transverseVertex R j μ κ * (R.dualLines j).shellProj = 0 ∧
      ∀ U v, IsClosedWord U v → Point.external ∈ v →
        (R.dualLines j).shellProj *
            closedWordIntegral (R.dualLines j) t u U 0 v (transverseVertex R j μ κ) *
          (R.dualLines j).shellProj = 0 := by
  have : CompleteSpace 𝔄 := FiniteDimensional.complete ℂ 𝔄
  have hT := (isRegular_lines hD R).2 j hj
  obtain ⟨X, hX, Y, hY, hV⟩ := transverseVertex_eq_rotation R hj μ κ
  rw [hV]
  refine ⟨sandwich_rotation_add_epsilon_mul R hj (shellProj_mul_mul_shellProj_eq_zero R hX)
    (shellProj_mul_mul_shellProj_eq_zero R hY), fun U v hv hp => ?_⟩
  have hc : v.count Point.external = 1 := le_antisymm hv.2.1 (List.count_pos_iff.mpr hp)
  have hadd := (closedWordLinear (R.dualLines j) hT ht hu hv hc).map_add
    (infinitesimalRotation R j X) (epsilon 𝔄 * infinitesimalRotation R j Y)
  change closedWordIntegral (R.dualLines j) t u U 0 v
    (infinitesimalRotation R j X + epsilon 𝔄 * infinitesimalRotation R j Y) =
    closedWordIntegral (R.dualLines j) t u U 0 v (infinitesimalRotation R j X) +
      closedWordIntegral (R.dualLines j) t u U 0 v (epsilon 𝔄 * infinitesimalRotation R j Y)
    at hadd
  rw [hadd, closedWordIntegral_epsilon_mul (R.dualLines j) hT ht hu hv hc,
    closedWordIntegral_rotation hD R j hj t ht u hu U v hv X,
    closedWordIntegral_rotation hD R j hj t ht u hu U v hv Y]
  exact sandwich_rotation_add_epsilon_mul R hj
    (shellProj_mul_closedWordIntegral_mul_shellProj R hD ht hu hv hc hX)
    (shellProj_mul_closedWordIntegral_mul_shellProj R hD ht hu hv hc hY)

end Transverse

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [FiniteDimensional ℂ 𝔄]

/-- **The mass shell**: the subtracted self-energies vanish next to the projector on both sides, at
zero external momentum and to first order in the transfer, and the transverse part of a vertex
vanishes between the projectors. -/
theorem GammaRep.isOnShellAt (hD : Even D) (R : GammaRep D 𝔄) :
    R.lines.IsOnShell ∧ ∀ j ≠ 0, R.IsOnShellAt j :=
  ⟨isOnShell_lines R hD, fun _ hj _ ht _ hu => ⟨isOnShell_dualLines R hD hj _ ht _ hu,
    shellProj_mul_transverseVertex_mul_shellProj R hD hj ht hu⟩⟩

end

end QED.FourLoop.GroupV.SoftLimit
