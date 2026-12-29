/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.SoftLimit.ClosedWord
public import QED.FourLoop.GroupV.SoftLimit.HalfComponent
public import QED.FourLoop.GroupV.SoftLimit.Projection
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# A soft crossing photon under the integral

`GammaRep.hasIntegrandBound`: the integrand of the soft limit is bounded by a power of the aspects,
and by the ratio of the scales of two photons. `GammaRep.hasPhotonDeletion`: when a soft crossing
photon is deleted, the integrand changes by a factor and an error of the size `τ`.

* The projections are bilinear forms of the two halves of a word next to the projectors
  (`projectedHalves_eq_projectionForm`), so bounds for the halves give the first claim.
* The estimates for the halves with a soft photon contain the numbers `i κ₀` and `κ_j`, where `κ`
  is the momentum of the photon, as a dual number `scalarDual (i κ₀) (κ_j)`. It commutes with all
  matrices, and in a projection the transferCoefficient components of the two halves cancel
  (`projectionForm_scalarDual`). After the sum over the index of the photon only the time component
  is left (`norm_sum_sub_le_sum_norm`).
-/

@[expose] public section

open QED QED.FourLoop QED.DimReg MeasureTheory Set Filter Topology
open QED.DimReg.DilVal QED.FourLoop.GroupV.Word
open scoped Classical

namespace QED.FourLoop.GroupV.SoftLimit

noncomputable section

open LineAlgebra GammaRep

variable {D : ℕ} [NeZero D] {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄]

/-- The spatial directions. -/
private abbrev SpatialDirection (D : ℕ) [NeZero D] := {j : Fin D // j ≠ 0}

/-- A dual number for each spatial direction. -/
private abbrev DualFamily (D : ℕ) [NeZero D] (𝔄 : Type) := SpatialDirection D → Dual 𝔄

/-- A spatial direction. -/
private def firstSpatial (hD : 4 ≤ D) : SpatialDirection D :=
  ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this⟩

omit [NormedAlgebra ℂ 𝔄] in
/-- `reverseTransfer` keeps the norm. -/
private theorem norm_reverseTransfer (Y : Dual 𝔄ᵐᵒᵖ) : ‖reverseTransfer Y‖ = ‖Y‖ := by
  simp [reverseTransfer, TrivSqZeroExt.norm_def, MulOpposite.norm_unop]

/-- `reverseTransfer` is compatible with products with numbers. -/
private theorem reverseTransfer_smul (a : ℂ) (Y : Dual 𝔄ᵐᵒᵖ) :
    reverseTransfer (a • Y) = a • reverseTransfer Y := by
  ext <;> simp [reverseTransfer, MulOpposite.unop_smul]

omit [NormedAlgebra ℂ 𝔄] in
/-- `reverseTransfer` is compatible with differences. -/
private theorem reverseTransfer_sub (Y Y' : Dual 𝔄ᵐᵒᵖ) :
    reverseTransfer (Y - Y') = reverseTransfer Y - reverseTransfer Y' := by
  ext <;> simp [reverseTransfer, sub_eq_add_neg, add_comm]

/-- The half before the external vertex next to the projector. -/
private def projectedBefore (R : GammaRep D 𝔄) (t u : Times) (c : Sides)
    (T : Finset Photon) (x : MomentumSample D)
    (ν : Photon → Fin D) : DualFamily D 𝔄 :=
  fun j => halfBefore R t u c T x ν j * (R.dualLines j).shellProj

/-- The half behind the external vertex next to the projector, in the order of the word. -/
private def projectedBehind (R : GammaRep D 𝔄) (t u : Times) (c : Sides)
    (T : Finset Photon) (x : MomentumSample D)
    (ν : Photon → Fin D) : DualFamily D 𝔄 :=
  fun j => reverseTransfer (halfBehind R t u c T x ν j * (R.opposite.dualLines j).shellProj)

/-- The trace of `Q` times the first component. -/
private def traceFst (R : GammaRep D 𝔄) (Q : 𝔄) : Dual 𝔄 →ₗ[ℂ] ℂ where
  toFun z := R.trace (Q * z.fst)
  map_add' _ _ := by simp [mul_add]
  map_smul' a z := by
    change R.trace (Q * (a • z).fst) = a • R.trace (Q * z.fst)
    rw [TrivSqZeroExt.fst_smul, Algebra.mul_smul_comm, map_smul]

/-- The trace of the second component after a multiplication by `Q`. -/
private def traceSnd (R : GammaRep D 𝔄) (Q : 𝔄) : Dual 𝔄 →ₗ[ℂ] ℂ where
  toFun z := R.trace ((TrivSqZeroExt.inl Q * z : Dual 𝔄).snd)
  map_add' _ _ := by simp [mul_add]
  map_smul' a z := by
    rw [Algebra.mul_smul_comm a (TrivSqZeroExt.inl Q : Dual 𝔄) z,
      TrivSqZeroExt.snd_smul, map_smul]
    rfl

omit [NeZero D] in
/-- The formula for `traceFst`. -/
@[simp] private theorem traceFst_apply (R : GammaRep D 𝔄) (Q : 𝔄) (z : Dual 𝔄) :
    traceFst R Q z = R.trace (Q * z.fst) := rfl

omit [NeZero D] in
/-- The formula for `traceSnd`. -/
@[simp] private theorem traceSnd_apply (R : GammaRep D 𝔄) (Q : 𝔄) (z : Dual 𝔄) :
    traceSnd R Q z = R.trace ((TrivSqZeroExt.inl Q * z : Dual 𝔄).snd) := rfl

/-- The bilinear form that applies `f` to `Y j * G * X j`. -/
private def sandwichForm (j : SpatialDirection D) (G : 𝔄) (f : Dual 𝔄 →ₗ[ℂ] ℂ) :
    DualFamily D 𝔄 →ₗ[ℂ] DualFamily D 𝔄 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun Y X => f (Y j * TrivSqZeroExt.inl G * X j))
    (by intros; simp [add_mul])
    (by
      intro a Y X
      let g : Dual 𝔄 := TrivSqZeroExt.inl G
      change f ((a • Y j) * g * X j) = _
      rw [Algebra.smul_mul_assoc a (Y j) g, Algebra.smul_mul_assoc a (Y j * g) (X j), map_smul])
    (by intros; simp [mul_add])
    (by
      intro a Y X
      let g : Dual 𝔄 := TrivSqZeroExt.inl G
      change f ((Y j * g) * (a • X j)) = _
      rw [Algebra.mul_smul_comm a (Y j * g) (X j), map_smul])

/-- The projections as bilinear forms of the two halves next to the projectors. -/
private def projectionForm (R : GammaRep D 𝔄) (j₀ : SpatialDirection D) (mag : Bool) :
    DualFamily D 𝔄 →ₗ[ℂ] DualFamily D 𝔄 →ₗ[ℂ] ℂ :=
  if mag then
    (1 / (8 * ((D : ℂ) - 1) * (D - 2))) •
      (((((D : ℂ) - 1) ^ 2) • ∑ μ, sandwichForm j₀ (R.gamma μ) (traceFst R (R.gamma μ))) +
        (∑ j : SpatialDirection D, ∑ μ, sandwichForm j (R.gamma μ)
          (traceSnd R ((-1 / 2 : ℂ) • (R.gamma j * R.gamma μ - R.gamma μ * R.gamma j)))))
  else (-1 / 4 : ℂ) • ((1 / 2 : ℂ) • sandwichForm j₀ (Complex.I • R.gamma 0) (traceFst R 1))

/-- Photons of different kinds are different. -/
private theorem disjoint_photonsOfKind (c : Sides) (T : Finset Photon) {a b : Side} (hab : a ≠ b) :
    Disjoint (photonsOfKind c T a) (photonsOfKind c T b) := by
  refine Finset.disjoint_left.mpr fun i hi hj => hab ?_
  exact ((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hj).2

/-- The first component of the projector in dual numbers. -/
private theorem fst_shellProj_dualLines (R : GammaRep D 𝔄) (j : Fin D) :
    (R.dualLines j).shellProj.fst = R.lines.shellProj := by
  simp [LineAlgebra.shellProj, GammaRep.dualLines, GammaRep.lines]

/-- The projector in the opposite algebra. -/
private theorem unop_shellProj_opposite (R : GammaRep D 𝔄) :
    R.opposite.lines.shellProj.unop = R.lines.shellProj := by
  simp [LineAlgebra.shellProj, GammaRep.lines, GammaRep.opposite, MulOpposite.unop_smul]

/-- The integrand in terms of the bilinear forms of the projections. -/
private theorem projectedHalves_eq_projectionForm [FiniteDimensional ℂ 𝔄]
    (R : GammaRep D 𝔄) (j₀ : SpatialDirection D) (hD : Even D)
    (t u : Times) (ht : t ∈ orth Photon)
    (hu : u ∈ unitScales) (c : Sides) (T : Finset Photon) (mag : Bool) (x : MomentumSample D)
    (ν : Photon → Fin D) :
    projectedHalves R mag t u c T x ν = projectionForm R j₀ mag
      (projectedBehind R t u c T x ν) (projectedBefore R t u c T x ν) := by
  let y := (halfSeries R.opposite.lines t u x (photonsOfKind c T Side.crossing)
    (photonsOfKind c T Side.after)
    fun i => R.opposite.gamma (ν i)).unop
  let z := halfSeries R.lines t u x (photonsOfKind c T Side.crossing)
    (photonsOfKind c T Side.before) fun i => R.gamma (ν i)
  have hyz (j : Fin D) (hj : j ≠ 0) :
      (halfBehind R t u c T x ν j).fst = MulOpposite.op y ∧
      (halfBefore R t u c T x ν j).fst = z :=
    ⟨fst_halfSeries_dual hD R.opposite j hj t ht u hu x _ _ _,
      fst_halfSeries_dual hD R j hj t ht u hu x _ _ _⟩
  have hy (j : SpatialDirection D) : (projectedBehind R t u c T x ν j).fst =
    R.lines.shellProj * y := by
    simp [projectedBehind, reverseTransfer, fst_shellProj_dualLines, (hyz j j.2).1,
      unop_shellProj_opposite, MulOpposite.unop_mul]
  have hz (j : SpatialDirection D) : (projectedBefore R t u c T x ν j).fst =
    z * R.lines.shellProj := by
    simp [projectedBefore, (hyz j j.2).2, fst_shellProj_dualLines]
  have h := projection_eq_trace_shell hD R (halfBehind R t u c T x ν) (halfBefore R t u c T x ν)
    y z hyz
  change projection R mag y z _ _ = _
  cases mag
  · simpa [projection, projectionForm, sandwichForm, hy, hz, smul_eq_mul] using
      congrArg (fun a : ℂ => (-1 / 4) * a) h.2.1
  · have hsub (f : Fin D → ℂ) : (∑ j : SpatialDirection D, f j) = ∑ j with j ≠ 0, f j :=
      (Finset.sum_subtype _ (by simp) f).symm
    simp only [projection, ite_true, h.1, projectionForm, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sum_apply, sandwichForm, LinearMap.mk₂_apply,
      traceFst_apply, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, hy, hz,
      traceSnd_apply, smul_eq_mul]
    simp only [projectedBehind, projectedBefore, mul_assoc]
    rw [← hsub]

/-- A common factor of the two halves. -/
private theorem projectionForm_smul_smul (R : GammaRep D 𝔄) (j₀ : SpatialDirection D) (mag : Bool)
    (a : ℂ) (Y X : DualFamily D 𝔄) :
    projectionForm R j₀ mag (a • Y) (a • X) = a ^ 2 * projectionForm R j₀ mag Y X := by
  simp [pow_two, smul_eq_mul, mul_assoc]

/-- The dual numbers have finite dimension. -/
private theorem finiteDimensional_dual [FiniteDimensional ℂ 𝔄] : FiniteDimensional ℂ (Dual 𝔄) := by
  let f : Dual 𝔄 →ₗ[ℂ] 𝔄 × 𝔄 :=
    { toFun := fun z => (z.fst, z.snd)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine Module.Finite.of_injective f fun a b h => ?_
  exact TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The bilinear forms of the projections are bounded. -/
private theorem norm_projectionForm_le [FiniteDimensional ℂ 𝔄] (R : GammaRep D 𝔄)
    (j₀ : SpatialDirection D) :
    ∃ K : ℝ, 0 < K ∧ ∀ mag Y X, ‖projectionForm R j₀ mag Y X‖ ≤ K * (‖Y‖ * ‖X‖) := by
  let : FiniteDimensional ℂ (Dual 𝔄) := finiteDimensional_dual
  let : SeminormedAddCommGroup (DualFamily D 𝔄 →L[ℂ] ℂ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : NormedSpace ℂ (DualFamily D 𝔄 →L[ℂ] ℂ) := ContinuousLinearMap.toNormedSpace
  let F (b : Bool) := (projectionForm R j₀ b).toContinuousBilinearMap
  refine ⟨1 + ‖F false‖ + ‖F true‖, by positivity, fun b Y X => ?_⟩
  have hb : ‖F b‖ ≤ 1 + ‖F false‖ + ‖F true‖ := by
    cases b <;> linarith only [norm_nonneg (F false), norm_nonneg (F true)]
  exact ((F b).le_opNorm₂ Y X).trans (by rw [mul_assoc]; gcongr)

/-- `aspectWeight` increases with the set of photons and with the exponent. -/
private theorem aspectWeight_mono (x : MomentumSample D) {Z Z' : Finset Photon} (hZ : Z ⊆ Z')
    {N N' : ℕ} (hN : N ≤ N') : aspectWeight Z x N ≤ aspectWeight Z' x N' := by
  have ha (i : Photon) := ClosedWord.one_le_aspect (x i)
  have hp : 1 ≤ ∏ i ∈ Z', aspect (scaledMomentum 1 (x i)) := Finset.one_le_prod₀ fun i _ => ha i
  have hh : ∏ i ∈ Z, aspect (scaledMomentum 1 (x i)) ≤ ∏ i ∈ Z', aspect (scaledMomentum 1 (x i)) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hZ
      (fun i _ => zero_le_one.trans (ha i)) (fun i _ _ => ha i)
  exact (pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => zero_le_one.trans (ha i)) hh N).trans
    (pow_le_pow_right₀ hp hN)

/-- `aspectWeight` is positive. -/
private theorem aspectWeight_pos (Z : Finset Photon) (x : MomentumSample D) (N : ℕ) :
    0 < aspectWeight Z x N :=
  (show 0 < aspectWeight ∅ x 0 by simp [aspectWeight]).trans_le
    (aspectWeight_mono x (Finset.empty_subset Z) (Nat.zero_le N))

/-- `aspectWeight` for a sum of exponents. -/
private theorem aspectWeight_add (Z : Finset Photon) (x : MomentumSample D) (M N : ℕ) :
    aspectWeight Z x (M + N) = aspectWeight Z x M * aspectWeight Z x N := by
  simp only [aspectWeight, pow_add]

/-- A bound for the products of the norms of the matrices of the photons. -/
private def vertexConstant {E : Type} [Norm E] (v : Fin D → E) : ℝ :=
  ∏ _ : Photon, (1 + ∑ μ, ‖v μ‖)

omit [NeZero D] in
/-- The product of the norms of the matrices is at most `vertexConstant`. -/
private theorem prod_norm_vertex_le {E : Type} [NormedAddCommGroup E] (v : Fin D → E)
    (Z : Finset Photon) (ν : Photon → Fin D) : (∏ i ∈ Z, ‖v (ν i)‖) ≤ vertexConstant v := by
  let G := 1 + ∑ μ, ‖v μ‖
  have hG : 1 ≤ G := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  calc
    _ ≤ ∏ _ ∈ Z, G := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      (Finset.single_le_sum (fun k _ => norm_nonneg (v k)) (Finset.mem_univ (ν i))).trans
        (le_add_of_nonneg_left zero_le_one)
    _ ≤ vertexConstant v :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ Z)
        (fun _ _ => zero_le_one.trans hG) (fun _ _ _ => hG)

/-- `vertexConstant` is not negative. -/
private theorem vertexConstant_nonneg {E : Type} [NormedAddCommGroup E] (v : Fin D → E) :
    0 ≤ vertexConstant v :=
  (show (0 : ℝ) ≤ ∏ i ∈ (∅ : Finset Photon), ‖v ((fun _ : Photon => 0) i)‖ by simp).trans
    (prod_norm_vertex_le v ∅ fun _ => 0)

/-- The scales are positive. -/
private theorem scale_pos {u : Times} (hu : u ∈ unitScales) (i : Photon) : 0 < u i :=
  (Set.mem_univ_pi.mp hu.2) i

/-- A product of scales is not negative. -/
private theorem prod_scales_nonneg {u : Times} (hu : u ∈ unitScales) (Z : Finset Photon) :
    0 ≤ ∏ i ∈ Z, u i := Finset.prod_nonneg fun i _ => (scale_pos hu i).le

/-- The norm of a product with a number `w ≥ 0`. -/
private theorem norm_ofReal_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : ℝ} (hw : 0 ≤ w) (a : E) : ‖(w : ℂ) • a‖ = w * ‖a‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]

/-- The bounds for the halves of a word, times the scales of the crossing photons and next to the
projector, for all spatial directions together. -/
private theorem norm_scaled_halfSeries_le {E F : Type} [NormedRing E] [NormedAlgebra ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : SpatialDirection D → LineAlgebra D E) (hK : ∀ j, HasHalfBounds (K j))
    (v : Fin D → E) (φ : E → F) (hφ : ∀ a, ‖φ a‖ = ‖a‖) (t : Times) (ht : t ∈ orth Photon) :
    ∃ M : ℝ, ∃ N₀ : ℕ, 0 < M ∧ ∀ u ∈ unitScales, ∀ (x : MomentumSample D) (Z B : Finset Photon),
      Disjoint Z B → ∀ ν : Photon → Fin D,
      let W : SpatialDirection D → F := (↑(∏ i ∈ Z, u i) : ℂ) •
        fun j => φ (halfSeries (K j) t u x Z B (fun i => v (ν i)) * (K j).shellProj)
      let Q := M * aspectWeight Z x N₀
      ‖W‖ ≤ Q ∧ ∀ i ∈ B, ∀ r > 0, (∀ l ∈ Z, r ≤ u l) → ‖W‖ * r ≤ Q * u i := by
  choose C N hC hb using fun j => hK j t ht
  let H (j : SpatialDirection D) := C j * vertexConstant v * ‖(K j).shellProj‖
  have hH (j : SpatialDirection D) : 0 ≤ H j :=
    mul_nonneg (mul_nonneg (hC j).le (vertexConstant_nonneg v)) (norm_nonneg _)
  let M := 1 + ∑ j, H j
  have hM : 0 < M :=
    by dsimp [M]; exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => hH j)
  let N₀ := ∑ j, N j
  refine ⟨M, N₀, hM, fun u hu x Z B hZ ν => ?_⟩
  let w : ℝ := ∏ i ∈ Z, u i
  let Bnd (j : SpatialDirection D) := C j * aspectWeight Z x (N j) * ∏ i ∈ Z, ‖v (ν i)‖
  let W : SpatialDirection D → F := (w : ℂ) •
    fun j => φ (halfSeries (K j) t u x Z B (fun i => v (ν i)) * (K j).shellProj)
  let Q := M * aspectWeight Z x N₀
  have hQ : 0 ≤ Q := mul_nonneg hM.le (aspectWeight_pos Z x _).le
  have hw : 0 ≤ w := prod_scales_nonneg hu Z
  have hcoef (j : SpatialDirection D) : Bnd j * ‖(K j).shellProj‖ ≤ Q := by
    have hj : H j ≤ M :=
      (Finset.single_le_sum (fun k _ => hH k) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hNj : N j ≤ N₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    calc
      _ ≤ (C j * aspectWeight Z x (N j) * vertexConstant v) * ‖(K j).shellProj‖ := by
        dsimp only [Bnd]
        gcongr
        · exact mul_nonneg (hC j).le (aspectWeight_pos Z x _).le
        · exact prod_norm_vertex_le v Z ν
      _ = H j * aspectWeight Z x (N j) := by dsimp [H]; ring
      _ ≤ Q := mul_le_mul hj (aspectWeight_mono x (fun _ h => h) hNj)
        (aspectWeight_pos Z x _).le hM.le
  have hW (j : SpatialDirection D) :
      ‖W j‖ ≤ (‖halfSeries (K j) t u x Z B (fun i => v (ν i))‖ * w) * ‖(K j).shellProj‖ := by
    change ‖(w : ℂ) • φ _‖ ≤ _
    rw [norm_ofReal_smul hw, hφ, mul_comm ‖halfSeries (K j) t u x Z B (fun i => v (ν i))‖ w,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hw
  change ‖W‖ ≤ Q ∧ ∀ i ∈ B, ∀ r > 0, (∀ l ∈ Z, r ≤ u l) → ‖W‖ * r ≤ Q * u i
  refine ⟨(pi_norm_le_iff_of_nonneg hQ).mpr fun j => (hW j).trans ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (hb j u hu x Z B hZ (fun i => v (ν i))).1
      (norm_nonneg _)).trans (hcoef j)
  · intro i hi r hr hrZ
    rw [mul_comm ‖W‖, ← norm_ofReal_smul hr.le]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hQ (scale_pos hu i).le)).mpr fun j => ?_
    rw [Pi.smul_apply, norm_ofReal_smul hr.le, mul_comm r]
    calc
      _ ≤ ((‖halfSeries (K j) t u x Z B (fun i => v (ν i))‖ * w) * ‖(K j).shellProj‖) * r :=
        mul_le_mul_of_nonneg_right (hW j) hr.le
      _ = ((‖halfSeries (K j) t u x Z B (fun i => v (ν i))‖ * w) * r) * ‖(K j).shellProj‖ := by ring
      _ ≤ (Bnd j * u i) * ‖(K j).shellProj‖ := mul_le_mul_of_nonneg_right
        ((hb j u hu x Z B hZ (fun i => v (ν i))).2 i hi r hr hrZ) (norm_nonneg _)
      _ = (Bnd j * ‖(K j).shellProj‖) * u i := by ring
      _ ≤ Q * u i := mul_le_mul_of_nonneg_right (hcoef j) (scale_pos hu i).le

/-- A photon is crossing, before or behind the external vertex. -/
private theorem mem_photonsOfKind {c : Sides} {T : Finset Photon} {i : Photon} (hi : i ∈ T) :
    i ∈ photonsOfKind c T Side.crossing ∨ i ∈ photonsOfKind c T Side.before
      ∨ i ∈ photonsOfKind c T Side.after := by
  have hc (k : Side) : k = Side.crossing ∨ k = Side.before ∨ k = Side.after :=
    by fin_cases k <;> decide
  simpa only [photonsOfKind, Finset.mem_filter, hi, true_and] using hc (c i)

/-- The bilinear forms of the halves times the scales of the crossing photons. -/
private theorem scaled_projectedHalves [FiniteDimensional ℂ 𝔄] (R : GammaRep D 𝔄)
    (j₀ : SpatialDirection D) (hD : Even D)
    (t u : Times) (ht : t ∈ orth Photon)
    (hu : u ∈ unitScales) (c : Sides) (T : Finset Photon) (mag : Bool) (x : MomentumSample D)
    (ν : Photon → Fin D) :
    let w : ℂ := ↑(∏ i ∈ photonsOfKind c T Side.crossing, u i)
    projectionForm R j₀ mag (w • projectedBehind R t u c T x ν) (w • projectedBefore R t u c T x ν)
      =
      w ^ 2 * projectedHalves R mag t u c T x ν := by
  dsimp only
  rw [projectionForm_smul_smul,
    ← projectedHalves_eq_projectionForm R j₀ hD t u ht hu c T mag x ν]

/-- **The size of the integrand**: bounds for the halves of a word give a bound for the integrand of
the soft limit. -/
theorem GammaRep.hasIntegrandBound [FiniteDimensional ℂ 𝔄] (hD : Even D)
    (h4 : 4 ≤ D) (R : GammaRep D 𝔄)
    (h : ∀ j ≠ 0, (R.dualLines j).HasHalfBounds ∧ (R.opposite.dualLines j).HasHalfBounds) :
    R.HasIntegrandBound := by
  intro t ht
  let j₀ := firstSpatial h4
  obtain ⟨K, hK, hform⟩ := norm_projectionForm_le R j₀
  obtain ⟨Cx, Nx, hCx, hX⟩ := norm_scaled_halfSeries_le (fun j => R.dualLines j)
    (fun j => (h j j.2).1) (fun μ => TrivSqZeroExt.inl (R.gamma μ)) id (fun _ => rfl) t ht
  obtain ⟨Cy, Ny, hCy, hY⟩ := norm_scaled_halfSeries_le (fun j => R.opposite.dualLines j)
    (fun j => (h j j.2).2) (fun μ => TrivSqZeroExt.inl (R.opposite.gamma μ))
      reverseTransfer norm_reverseTransfer t ht
  refine ⟨K * Cy * Cx, Ny + Nx, by positivity, fun u hu c T mag x ν => ?_⟩
  let Z := photonsOfKind c T Side.crossing
  let w : ℝ := ∏ i ∈ Z, u i
  let X : DualFamily D 𝔄 := (w : ℂ) • projectedBefore R t u c T x ν
  let Y : DualFamily D 𝔄 := (w : ℂ) • projectedBehind R t u c T x ν
  let Qx := Cx * aspectWeight Z x Nx
  let Qy := Cy * aspectWeight Z x Ny
  have hQx : 0 ≤ Qx := mul_nonneg hCx.le (aspectWeight_pos Z x Nx).le
  have hQy : 0 ≤ Qy := mul_nonneg hCy.le (aspectWeight_pos Z x Ny).le
  have hx := hX u hu x Z (photonsOfKind c T Side.before) (disjoint_photonsOfKind c T (by decide)) ν
  have hy := hY u hu x Z (photonsOfKind c T Side.after) (disjoint_photonsOfKind c T (by decide)) ν
  change ‖X‖ ≤ Qx ∧ _ at hx
  change ‖Y‖ ≤ Qy ∧ _ at hy
  have hread : ‖projectedHalves R mag t u c T x ν‖ * ∏ i ∈ Z, u i ^ 2 =
    ‖projectionForm R j₀ mag Y X‖ := by
    rw [show projectionForm R j₀ mag Y X = (w : ℂ) ^ 2 * projectedHalves R mag t u c T x ν from
      scaled_projectedHalves R j₀ hD t u ht hu c T mag x ν]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (prod_scales_nonneg hu Z),
      Finset.prod_pow, mul_comm]
  have hQ : K * (Qy * Qx) = K * Cy * Cx * aspectWeight Z x (Ny + Nx) := by
    rw [aspectWeight_add]
    dsimp [Qx, Qy]
    ring
  change _ ≤ K * Cy * Cx * aspectWeight Z x (Ny + Nx) ∧
    ∀ i ∈ T, ∀ r > 0, (∀ l ∈ Z, r ≤ u l) → _
  rw [hread, ← hQ]
  have hF := hform mag Y X
  have hplain : ‖projectionForm R j₀ mag Y X‖ ≤ K * (Qy * Qx) :=
    hF.trans (mul_le_mul_of_nonneg_left (mul_le_mul hy.1 hx.1 (norm_nonneg _) hQy) hK.le)
  refine ⟨hplain, fun i hi r hr hrZ => ?_⟩
  rcases mem_photonsOfKind (c := c) hi with hz | hl | hh
  · exact mul_le_mul hplain (hrZ i hz) hr.le (by positivity)
  · calc
      _ ≤ K * (‖Y‖ * ‖X‖) * r := mul_le_mul_of_nonneg_right hF hr.le
      _ = K * (‖Y‖ * (‖X‖ * r)) := by ring
      _ ≤ K * (Qy * (Qx * u i)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hy.1 (hx.2 i hl r hr hrZ) (mul_nonneg (norm_nonneg _) hr.le) hQy) hK.le
      _ = _ := by ring
  · calc
      _ ≤ K * (‖Y‖ * ‖X‖) * r := mul_le_mul_of_nonneg_right hF hr.le
      _ = K * ((‖Y‖ * r) * ‖X‖) := by ring
      _ ≤ K * ((Qy * u i) * Qx) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hy.2 i hh r hr hrZ) hx.1 (norm_nonneg _) (mul_nonneg hQy (scale_pos hu i).le))
          hK.le
      _ = _ := by ring

/-- The dual number `a + ε b` as a dual number of matrices. -/
private def scalarDual (a b : ℂ) : Dual 𝔄 :=
  .inl (a • 1) + .inr (b • 1)

/-- The components of `scalarDual a b * z`. -/
private theorem scalarDual_mul (a b : ℂ) (z : Dual 𝔄) :
    scalarDual a b * z = ⟨a • z.fst, a • z.snd + b • z.fst⟩ := by
  apply TrivSqZeroExt.ext
  · simp only [scalarDual, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_mk,
      add_zero, Algebra.smul_mul_assoc, one_mul]
  · simp only [scalarDual, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mk, add_zero, zero_add, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Algebra.smul_mul_assoc, one_mul]

/-- `scalarDual a b` commutes with all dual numbers. -/
private theorem scalarDual_commute (a b : ℂ) (z : Dual 𝔄) : Commute (scalarDual a b) z := by
  change scalarDual a b * z = z * scalarDual a b
  rw [scalarDual_mul]
  apply TrivSqZeroExt.ext
  · simp only [scalarDual, TrivSqZeroExt.fst_mk, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, Algebra.mul_smul_comm, mul_one]
  · simp only [scalarDual, TrivSqZeroExt.snd_mk, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, Algebra.mul_smul_comm, mul_one, add_comm]

/-- `reverseTransfer` changes the sign of the second coefficient of `scalarDual`. -/
private theorem reverseTransfer_scalarDual_mul (a b : ℂ) (z : Dual 𝔄ᵐᵒᵖ) :
    reverseTransfer (scalarDual a b * z) = scalarDual a (-b) * reverseTransfer z := by
  rw [scalarDual_mul, scalarDual_mul]
  apply TrivSqZeroExt.ext <;>
    simp [reverseTransfer, MulOpposite.unop_smul, neg_add_rev, add_comm]

/-- The product `(a - ε b) (a + ε b) = a ^ 2`. -/
private theorem scalarDual_neg_mul (a b : ℂ) :
    (scalarDual a (-b) * scalarDual a b : Dual 𝔄) = (a ^ 2) • (1 : Dual 𝔄) := by
  rw [scalarDual_mul]
  apply TrivSqZeroExt.ext <;> simp [scalarDual, smul_smul, pow_two, mul_comm b a]

/-- The second coefficients cancel in a product with `a - ε b` on the left and `a + ε b` on the
right. -/
private theorem scalarDual_sandwich (a b : ℂ) (Y G X : Dual 𝔄) :
    (scalarDual a (-b) * Y) * G * (scalarDual a b * X) = (a ^ 2) • (Y * G * X) := by
  calc
    _ = scalarDual a (-b) * ((Y * G) * scalarDual a b) * X := by simp only [mul_assoc]
    _ = (scalarDual a (-b) * scalarDual a b) * (Y * G * X) := by
      rw [← (scalarDual_commute a b (Y * G)).eq]
      simp only [mul_assoc]
    _ = _ := by
      rw [scalarDual_neg_mul, Algebra.smul_mul_assoc (a ^ 2) (1 : Dual 𝔄) (Y * G * X), one_mul]

/-- In the projections the second coefficients of `scalarDual` cancel. -/
private theorem projectionForm_scalarDual (R : GammaRep D 𝔄) (j₀ : SpatialDirection D) (mag : Bool)
    (a : ℂ) (b : SpatialDirection D → ℂ) (Y X : DualFamily D 𝔄) :
    projectionForm R j₀ mag (fun j => scalarDual a (-(b j)) * Y j)
      (fun j => scalarDual a (b j) * X j) = a ^ 2 * projectionForm R j₀ mag Y X := by
  cases mag <;>
    simp only [projectionForm, Bool.false_eq_true, ite_false, ite_true, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.sum_apply, sandwichForm, LinearMap.mk₂_apply,
      scalarDual_sandwich, map_smul, smul_eq_mul, ← Finset.mul_sum] <;> ring

/-- The norm of `scalarDual a b`. -/
private theorem norm_scalarDual (a b : ℂ) :
    ‖(scalarDual a b : Dual 𝔄)‖ = (‖a‖ + ‖b‖) * ‖(1 : 𝔄)‖ := by
  simp [scalarDual, TrivSqZeroExt.norm_def, norm_smul, add_mul]

/-- The number `i` for the time component. -/
private def timeCoefficient (μ : Fin D) : ℂ := if μ = 0 then Complex.I else 0

/-- The number one for the component `j`. -/
private def transferCoefficient (j μ : Fin D) : ℂ := if μ = j then 1 else 0

/-- The scales with the soft photons at `τ` are in the unit cube. -/
private theorem softScales_mem_unitScales (S : Finset Photon) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    softScales S τ ∈ unitScales := by
  refine ⟨fun i => ⟨?_, ?_⟩, Set.mem_univ_pi.mpr fun i => ?_⟩
  · by_cases hi : i ∈ S <;> simp [softScales, hi, hτ.1.le]
  · by_cases hi : i ∈ S <;> simp [softScales, hi, hτ.2]
  · change 0 < softScales S τ i
    by_cases hi : i ∈ S <;> simp [softScales, hi, hτ.1]

/-- The product of the scales of the crossing photons without one soft photon. -/
private theorem prod_softScales_erase_mul {S Z : Finset Photon} {τ : ℝ}
    {i : Photon} (hi : i ∈ Z ∩ S) :
    (∏ l ∈ Z.erase i, softScales S τ l) * τ = ∏ l ∈ Z, softScales S τ l := by
  rw [← Finset.prod_erase_mul Z (softScales S τ) (Finset.mem_inter.mp hi).1]
  simp [softScales, (Finset.mem_inter.mp hi).2]

/-- The photons of a kind after the removal of one photon. -/
private theorem photonsOfKind_erase (c : Sides) (T : Finset Photon) (a : Side) (i : Photon) :
    photonsOfKind c (T.erase i) a = (photonsOfKind c T a).erase i := Finset.filter_erase _ _ _

/-- The removal of a crossing photon does not change the other kinds. -/
private theorem photonsOfKind_erase_of_crossing {c : Sides} {T : Finset Photon}
    {a : Side} {i : Photon}
    (hi : i ∈ photonsOfKind c T Side.crossing) (ha : Side.crossing ≠ a) :
      photonsOfKind c (T.erase i) a = photonsOfKind c T a := by
  rw [photonsOfKind_erase, Finset.erase_eq_of_notMem]
  exact fun hj => Finset.disjoint_left.mp (disjoint_photonsOfKind c T ha) hi hj

omit [NeZero D] in
/-- A change of the index of one photon changes only its matrix. -/
private theorem comp_update {E : Type} (v : Fin D → E) (ν : Photon → Fin D)
    (i : Photon) (μ : Fin D) :
    Function.update (fun k => v (ν k)) i (v μ) = fun k => v (Function.update ν i μ k) := by
  funext k
  by_cases h : k = i <;> simp [h, Function.update_of_ne]

/-- The estimate for the halves of a word with a soft photon, times the scales of the crossing
photons. -/
private theorem norm_scaled_halfSeries_sub_le (R : GammaRep D 𝔄)
    (hn : ∀ j : SpatialDirection D, HasSoftPhotonBound R j) (t : Times) (ht : t ∈ orth Photon) :
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ (S : Finset Photon) (τ : ℝ), τ ∈ Ioc (0 : ℝ) 1 →
      ∀ (x : MomentumSample D) (Z B : Finset Photon), Disjoint Z B →
        ∀ i ∈ Z ∩ S, ∀ (ν : Photon → Fin D)
      (μ : Fin D) (j : SpatialDirection D),
      let u := softScales S τ
      let w : ℂ := ↑(∏ l ∈ Z, u l)
      let w₀ : ℂ := ↑(∏ l ∈ Z.erase i, u l)
      let v (k : Photon) : Dual 𝔄 := .inl (R.gamma (ν k))
      let X := halfSeries (R.dualLines j) t u x Z B
        (fun k => .inl (R.gamma (Function.update ν i μ k))) * (R.dualLines j).shellProj
      let X₀ := halfSeries (R.dualLines j) t u x (Z.erase i) B v * (R.dualLines j).shellProj
      let κ := scaledMomentum 1 (x i)
      ‖scalarDual (Complex.I * κ 0) (κ j) * (w • X) -
        scalarDual (timeCoefficient μ) (transferCoefficient j μ) * (w₀ • X₀)‖ ≤
          τ * C * aspectWeight Z x N := by
  choose C N hC hb using fun j => hn j t ht
  let M := (1 + ∑ j, C j) * vertexConstant (fun μ => (TrivSqZeroExt.inl (R.gamma μ) : Dual 𝔄))
  let N₀ := ∑ j, N j
  have hM : 0 ≤ M := mul_nonneg
    (zero_le_one.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hC j).le)))
    (vertexConstant_nonneg _)
  refine ⟨M + 1, N₀, by positivity, fun S τ hτ x Z B hZ i hi ν μ j => ?_⟩
  let u := softScales S τ
  let w : ℝ := ∏ l ∈ Z, u l
  let w₀ : ℝ := ∏ l ∈ Z.erase i, u l
  let v := fun μ => (TrivSqZeroExt.inl (R.gamma μ) : Dual 𝔄)
  let κ := scaledMomentum 1 (x i)
  let p : Dual 𝔄 := scalarDual (Complex.I * κ 0) (κ j)
  let q : Dual 𝔄 := scalarDual (timeCoefficient μ) (transferCoefficient j μ)
  let X := halfSeries (R.dualLines j) t u x Z B (fun k => v (Function.update ν i μ k)) *
    (R.dualLines j).shellProj
  let X₀ := halfSeries (R.dualLines j) t u x (Z.erase i) B (fun k => v (ν k)) *
    (R.dualLines j).shellProj
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ.1)
  have hw₀ : (w : ℂ) * (τ : ℂ)⁻¹ = (w₀ : ℂ) := by
    rw [← show w₀ * τ = w from prod_softScales_erase_mul hi, Complex.ofReal_mul, mul_assoc,
      mul_inv_cancel₀ hτc, mul_one]
  have hw : 0 ≤ w := prod_scales_nonneg (softScales_mem_unitScales S hτ) Z
  have he : p * ((w : ℂ) • X) - q * ((w₀ : ℂ) • X₀) =
      (w : ℂ) • (p * X - (τ : ℂ)⁻¹ • (q * X₀)) := by
    rw [Algebra.mul_smul_comm (w : ℂ) p X, Algebra.mul_smul_comm (w₀ : ℂ) q X₀,
      smul_sub, smul_smul, hw₀]
  change ‖p * ((w : ℂ) • X) - q * ((w₀ : ℂ) • X₀)‖ ≤ τ * (M + 1) * aspectWeight Z x N₀
  rw [he, norm_ofReal_smul hw (p * X - (τ : ℂ)⁻¹ • (q * X₀)), mul_comm w]
  let X' := halfSeries (R.dualLines j) t u x Z B (Function.update (fun k => v (ν k)) i (v μ)) *
    (R.dualLines j).shellProj
  have hnear : ‖p * X' - (τ : ℂ)⁻¹ • (q * X₀)‖ * w ≤
      τ * C j * aspectWeight Z x (N j) * ∏ l ∈ Z.erase i, ‖v (ν l)‖ :=
    hb j S τ hτ x Z B hZ i hi μ (fun k => v (ν k))
  have hX' : X' = X := by
    dsimp only [X', X]
    rw [comp_update v ν i μ]
  rw [hX'] at hnear
  have hCj : C j ≤ 1 + ∑ j, C j :=
    (Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hNj : N j ≤ N₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hp := aspectWeight_mono x (fun _ h => h : Z ⊆ Z) hNj
  have hcoeff : C j * (∏ l ∈ Z.erase i, ‖v (ν l)‖) ≤ M + 1 :=
    (mul_le_mul hCj (prod_norm_vertex_le v (Z.erase i) ν)
      (Finset.prod_nonneg fun l _ => norm_nonneg (v (ν l)))
      (zero_le_one.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (hC k).le)))).trans
      (le_add_of_nonneg_right zero_le_one)
  calc
    _ ≤ _ := hnear
    _ = τ * ((C j * ∏ l ∈ Z.erase i, ‖v (ν l)‖) * aspectWeight Z x (N j)) := by ring
    _ ≤ _ := by
      rw [mul_assoc τ (M + 1)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hcoeff hp (aspectWeight_pos Z x _).le
        (by positivity)) hτ.1.le

/-- The time component of the momentum of a photon is not small, and its components are bounded by
the aspect. -/
private theorem norm_scaledMomentum_apply_bounds (x : Fin D → ℝ) :
    (1 / 16 : ℝ) ≤ ‖scaledMomentum 1 x 0‖ ∧ ∀ j, ‖scaledMomentum 1 x j‖ ≤
      aspect (scaledMomentum 1 x) := by
  have hh : (scaledMomentum 1 x 0).im = (1 / 16 : ℝ) := (height_add_scaledMomentum D 1 x one_pos).1
  refine ⟨hh ▸ Complex.im_le_norm (scaledMomentum 1 x 0), fun j => (norm_le_pi_norm _ j).trans ?_⟩
  change ‖scaledMomentum 1 x‖ ≤ 1 + ‖scaledMomentum 1 x‖ / (scaledMomentum 1 x 0).im
  rw [hh]
  have hd : ‖scaledMomentum 1 x‖ ≤ ‖scaledMomentum 1 x‖ / (1 / 16 : ℝ) := by
    apply (le_div_iff₀ (by norm_num)).mpr
    nlinarith only [norm_nonneg (scaledMomentum 1 x)]
  exact hd.trans (le_add_of_nonneg_left zero_le_one)

/-- A bound for `scalarDual a b` from bounds for its coefficients. -/
private theorem norm_scalarDual_le {a b : ℂ} {P : ℝ} (ha : ‖a‖ ≤ P) (hb : ‖b‖ ≤ P) :
    ‖(scalarDual a b : Dual 𝔄)‖ ≤ (2 * ‖(1 : 𝔄)‖) * P := by
  rw [norm_scalarDual]
  calc
    _ ≤ (P + P) * ‖(1 : 𝔄)‖ := mul_le_mul_of_nonneg_right (add_le_add ha hb) (norm_nonneg _)
    _ = _ := by ring

/-- The multiplication of a family by the numbers `scalarDual a (b j)`. -/
private def scaleFamily (a : ℂ) (b : SpatialDirection D → ℂ) (X : DualFamily D 𝔄) :
    DualFamily D 𝔄 := fun j => scalarDual a (b j) * X j

/-- A bound for `scaleFamily`. -/
private theorem norm_scaleFamily_le (a : ℂ) (b : SpatialDirection D → ℂ) (X : DualFamily D 𝔄)
    {M N : ℝ} (hM : 0 ≤ M) (hX : ‖X‖ ≤ N) (h : ∀ j, ‖(scalarDual a (b j) : Dual 𝔄)‖ ≤ M) :
    ‖scaleFamily a b X‖ ≤ M * N := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM ((norm_nonneg _).trans hX))).mpr fun j => ?_
  exact (norm_mul_le _ _).trans
    (mul_le_mul (h j) ((norm_le_pi_norm X j).trans hX) (norm_nonneg _) hM)

/-- `reverseTransfer` keeps the norm of the error in the estimate for a soft photon. -/
private theorem norm_reverseTransfer_sub (a b c d : ℂ) (Y Y₀ : Dual 𝔄ᵐᵒᵖ) :
    ‖scalarDual a (-b) * reverseTransfer Y - scalarDual c (-d) * reverseTransfer Y₀‖ =
      ‖scalarDual a b * Y - scalarDual c d * Y₀‖ := by
  rw [← reverseTransfer_scalarDual_mul, ← reverseTransfer_scalarDual_mul, ← reverseTransfer_sub,
    norm_reverseTransfer]

/-- The difference of two values of a bounded bilinear form. -/
private theorem norm_bilinear_sub_le (F : DualFamily D 𝔄 →ₗ[ℂ] DualFamily D 𝔄 →ₗ[ℂ] ℂ)
    (K : ℝ) (hF : ∀ Y X, ‖F Y X‖ ≤ K * (‖Y‖ * ‖X‖)) (Y X Y₀ X₀ : DualFamily D 𝔄) :
    ‖F Y X - F Y₀ X₀‖ ≤ K * (‖Y - Y₀‖ * ‖X‖ + ‖Y₀‖ * ‖X - X₀‖) := by
  have h : F Y X - F Y₀ X₀ = F (Y - Y₀) X + F Y₀ (X - X₀) := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [h, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hF _ _) (hF _ _))

/-- After the sum over the index of the soft photon only the time component of its momentum is
left. -/
private theorem norm_sum_sub_le_sum_norm (R : GammaRep D 𝔄) (j₀ : SpatialDirection D) (mag : Bool)
    (κ : Momentum D) (hκ : (1 / 16 : ℝ) ≤ ‖κ 0‖)
    (Y X : Fin D → DualFamily D 𝔄) (Y₀ X₀ : DualFamily D 𝔄) :
    let F := projectionForm R j₀ mag
    let UY (μ : Fin D) := scaleFamily (Complex.I * κ 0) (fun j => -κ j) (Y μ)
    let UX (μ : Fin D) := scaleFamily (Complex.I * κ 0) (fun j => κ j) (X μ)
    let VY (μ : Fin D) := scaleFamily (timeCoefficient μ) (fun j => -transferCoefficient j μ) Y₀
    let VX (μ : Fin D) := scaleFamily (timeCoefficient μ) (fun j => transferCoefficient j μ) X₀
    ‖(∑ μ, F (Y μ) (X μ)) - (κ 0 ^ 2)⁻¹ * F Y₀ X₀‖ ≤
      256 * ∑ μ, ‖F (UY μ) (UX μ) - F (VY μ) (VX μ)‖ := by
  dsimp only
  let F := projectionForm R j₀ mag
  let UY (μ : Fin D) := scaleFamily (Complex.I * κ 0) (fun j => -κ j) (Y μ)
  let UX (μ : Fin D) := scaleFamily (Complex.I * κ 0) (fun j => κ j) (X μ)
  let VY (μ : Fin D) := scaleFamily (timeCoefficient μ) (fun j => -transferCoefficient j μ) Y₀
  let VX (μ : Fin D) := scaleFamily (timeCoefficient μ) (fun j => transferCoefficient j μ) X₀
  let Δ := (∑ μ, F (Y μ) (X μ)) - (κ 0 ^ 2)⁻¹ * F Y₀ X₀
  let E := ∑ μ, (F (UY μ) (UX μ) - F (VY μ) (VX μ))
  have hu (μ : Fin D) : F (UY μ) (UX μ) = -(κ 0 ^ 2) * F (Y μ) (X μ) := by
    calc
      _ = (Complex.I * κ 0) ^ 2 * F (Y μ) (X μ) :=
        projectionForm_scalarDual R j₀ mag (Complex.I * κ 0) (fun j => κ j) (Y μ) (X μ)
      _ = _ := by rw [mul_pow, Complex.I_sq, neg_one_mul]
  have hv (μ : Fin D) : F (VY μ) (VX μ) = if μ = 0 then -F Y₀ X₀ else 0 := by
    calc
      _ = (timeCoefficient μ) ^ 2 * F Y₀ X₀ :=
        projectionForm_scalarDual R j₀ mag (timeCoefficient μ) (fun j => transferCoefficient j μ)
          Y₀ X₀
      _ = _ := by by_cases h : μ = 0 <;> simp [timeCoefficient, h, Complex.I_sq]
  have hκ₀ : κ 0 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 16).trans_le hκ)
  have hfac : (-(κ 0 ^ 2)) * (κ 0 ^ 2)⁻¹ = (-1 : ℂ) := by
    rw [neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hκ₀)]
  have he : E = -(κ 0 ^ 2) * Δ := by
    dsimp only [E, Δ]
    rw [Finset.sum_sub_distrib]
    simp only [hu, hv, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_sub, ← mul_assoc (-(κ 0 ^ 2)) ((κ 0 ^ 2)⁻¹) (F Y₀ X₀), hfac, neg_one_mul]
  have hsq : (1 / 256 : ℝ) ≤ ‖-(κ 0 ^ 2)‖ := by
    rw [norm_neg, norm_pow]
    calc
      _ = (1 / 16 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hκ 2
  change ‖Δ‖ ≤ 256 * ∑ μ, ‖F (UY μ) (UX μ) - F (VY μ) (VX μ)‖
  calc
    _ ≤ 256 * ‖E‖ := by
      rw [he, norm_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hsq (norm_nonneg Δ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)

/-- The change of the integrand by the deletion of a photon, in terms of the bilinear forms. -/
private theorem norm_projectedHalves_sub_eq [FiniteDimensional ℂ 𝔄] (R : GammaRep D 𝔄)
    (j₀ : SpatialDirection D) (hD : Even D)
    (t : Times) (ht : t ∈ orth Photon)
    (S : Finset Photon) (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) (c : Sides) (T : Finset Photon)
    (mag : Bool) (x : MomentumSample D) (ν : Photon → Fin D) (i : Photon)
    (hi : i ∈ photonsOfKind c T Side.crossing ∩ S) :
    let u := softScales S τ
    let Z := photonsOfKind c T Side.crossing
    let w : ℂ := ↑(∏ l ∈ Z, u l)
    let w₀ : ℂ := ↑(∏ l ∈ Z.erase i, u l)
    let F := projectionForm R j₀ mag
    let Y (μ : Fin D) := w • projectedBehind R t u c T x (Function.update ν i μ)
    let X (μ : Fin D) := w • projectedBefore R t u c T x (Function.update ν i μ)
    let Y₀ := w₀ • projectedBehind R t u c (T.erase i) x ν
    let X₀ := w₀ • projectedBefore R t u c (T.erase i) x ν
    ‖(τ : ℂ) ^ 2 * ∑ μ, projectedHalves R mag t u c T x (Function.update ν i μ) -
        (scaledMomentum 1 (x i) 0 ^ 2)⁻¹ * projectedHalves R mag t u c (T.erase i) x ν‖ *
          ∏ l ∈ Z.erase i, u l ^ 2 =
      ‖(∑ μ, F (Y μ) (X μ)) - (scaledMomentum 1 (x i) 0 ^ 2)⁻¹ * F Y₀ X₀‖ := by
  dsimp only
  let u := softScales S τ
  let Z := photonsOfKind c T Side.crossing
  let w : ℝ := ∏ l ∈ Z, u l
  let w₀ : ℝ := ∏ l ∈ Z.erase i, u l
  let q := (scaledMomentum 1 (x i) 0 ^ 2)⁻¹
  let r (μ : Fin D) := projectedHalves R mag t u c T x (Function.update ν i μ)
  let r₀ := projectedHalves R mag t u c (T.erase i) x ν
  have hu := softScales_mem_unitScales S hτ
  let Y (μ : Fin D) := (w : ℂ) • projectedBehind R t u c T x (Function.update ν i μ)
  let X (μ : Fin D) := (w : ℂ) • projectedBefore R t u c T x (Function.update ν i μ)
  let Y₀ := (w₀ : ℂ) • projectedBehind R t u c (T.erase i) x ν
  let X₀ := (w₀ : ℂ) • projectedBefore R t u c (T.erase i) x ν
  let F := projectionForm R j₀ mag
  have ha (μ : Fin D) : F (Y μ) (X μ) = (w : ℂ) ^ 2 * r μ :=
    scaled_projectedHalves R j₀ hD t u ht hu c T mag x (Function.update ν i μ)
  have hb := scaled_projectedHalves R j₀ hD t u ht hu c (T.erase i) mag x ν
  dsimp only at hb
  rw [photonsOfKind_erase] at hb
  change F Y₀ X₀ = (w₀ : ℂ) ^ 2 * r₀ at hb
  change ‖(τ : ℂ) ^ 2 * ∑ μ, r μ - q * r₀‖ * ∏ l ∈ Z.erase i, u l ^ 2 =
    ‖(∑ μ, F (Y μ) (X μ)) - q * F Y₀ X₀‖
  simp only [ha, hb]
  change ‖(τ : ℂ) ^ 2 * ∑ μ, r μ - q * r₀‖ * ∏ l ∈ Z.erase i, u l ^ 2 =
    ‖(∑ μ, (w : ℂ) ^ 2 * r μ) - q * ((w₀ : ℂ) ^ 2 * r₀)‖
  have hw : (w : ℂ) = (w₀ : ℂ) * (τ : ℂ) := by
    exact_mod_cast (prod_softScales_erase_mul hi).symm
  have h : (∑ μ, (w : ℂ) ^ 2 * r μ) - q * ((w₀ : ℂ) ^ 2 * r₀) =
      (w₀ : ℂ) ^ 2 * ((τ : ℂ) ^ 2 * ∑ μ, r μ - q * r₀) := by
    rw [← Finset.mul_sum, hw, mul_pow]
    ring
  rw [h, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (prod_scales_nonneg hu _),
    Finset.prod_pow, mul_comm]

/-- The error of the deletion from the errors of the two halves. -/
private theorem norm_sum_sub_le (R : GammaRep D 𝔄) (j₀ : SpatialDirection D) (mag : Bool)
    (κ : Momentum D) (hκ : (1 / 16 : ℝ) ≤ ‖κ 0‖) (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ Y X, ‖projectionForm R j₀ mag Y X‖ ≤ K * (‖Y‖ * ‖X‖))
    (Y X : Fin D → DualFamily D 𝔄) (Y₀ X₀ : DualFamily D 𝔄)
    (Mx My Ex Ey : ℝ) :
    let F := projectionForm R j₀ mag
    let UY (μ : Fin D) := scaleFamily (Complex.I * κ 0) (fun j => -κ j) (Y μ)
    let UX (μ : Fin D) := scaleFamily (Complex.I * κ 0) (fun j => κ j) (X μ)
    let VY (μ : Fin D) := scaleFamily (timeCoefficient μ) (fun j => -transferCoefficient j μ) Y₀
    let VX (μ : Fin D) := scaleFamily (timeCoefficient μ) (fun j => transferCoefficient j μ) X₀
    (∀ μ, ‖UX μ‖ ≤ Mx) → (∀ μ, ‖VY μ‖ ≤ My) →
    (∀ μ, ‖UX μ - VX μ‖ ≤ Ex) → (∀ μ, ‖UY μ - VY μ‖ ≤ Ey) →
    ‖(∑ μ, F (Y μ) (X μ)) - (κ 0 ^ 2)⁻¹ * F Y₀ X₀‖ ≤
      256 * (D : ℝ) * (K * (Ey * Mx + My * Ex)) := by
  dsimp only
  intro hx hy hxe hye
  refine (norm_sum_sub_le_sum_norm R j₀ mag κ hκ Y X Y₀ X₀).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← show (∑ _ : Fin D, K * (Ey * Mx + My * Ex)) =
    (D : ℝ) * (K * (Ey * Mx + My * Ex)) by simp [nsmul_eq_mul]]
  refine Finset.sum_le_sum fun μ _ => ?_
  refine (norm_bilinear_sub_le _ K hF _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact add_le_add (mul_le_mul (hye μ) (hx μ) (norm_nonneg _) ((norm_nonneg _).trans (hye μ)))
    (mul_le_mul (hy μ) (hxe μ) (norm_nonneg _) ((norm_nonneg _).trans (hy μ)))

/-- **The deletion of a soft crossing photon** under the integral. -/
theorem GammaRep.hasPhotonDeletion [FiniteDimensional ℂ 𝔄] (hD : Even D)
    (h4 : 4 ≤ D) (R : GammaRep D 𝔄)
    (h : ∀ j ≠ 0, (R.dualLines j).HasHalfBounds ∧ (R.opposite.dualLines j).HasHalfBounds ∧
      R.HasSoftPhotonBound j ∧ R.opposite.HasSoftPhotonBound j) :
    R.HasPhotonDeletion := by
  intro t ht
  let j₀ := firstSpatial h4
  obtain ⟨K, hK, hform⟩ := norm_projectionForm_le R j₀
  obtain ⟨Cx, Nx, hCx, hX⟩ := norm_scaled_halfSeries_le (fun j => R.dualLines j)
    (fun j => (h j j.2).1) (fun μ => TrivSqZeroExt.inl (R.gamma μ)) id (fun _ => rfl) t ht
  obtain ⟨Cy, Ny, hCy, hY⟩ := norm_scaled_halfSeries_le (fun j => R.opposite.dualLines j)
    (fun j => (h j j.2).2.1) (fun μ => TrivSqZeroExt.inl (R.opposite.gamma μ))
      reverseTransfer norm_reverseTransfer t ht
  obtain ⟨Ex, NEx, hEx, heX⟩ := norm_scaled_halfSeries_sub_le R (fun j => (h j j.2).2.2.1) t ht
  obtain ⟨Ey, NEy, hEy, heY⟩ :=
    norm_scaled_halfSeries_sub_le R.opposite (fun j => (h j j.2).2.2.2) t ht
  let H := 1 + 2 * ‖(1 : 𝔄)‖
  have hH : 0 < H := by dsimp [H]; positivity
  let N := Nx + Ny + NEx + NEy
  let C := 256 * (D : ℝ) * K * H * (Ey * Cx + Cy * Ex)
  have hDC : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, 1 + N + N, hC, fun S τ hτ c T mag x ν i hi => ?_⟩
  let Z := photonsOfKind c T Side.crossing
  let u := softScales S τ
  let w : ℝ := ∏ l ∈ Z, u l
  let w₀ : ℝ := ∏ l ∈ Z.erase i, u l
  let κ := scaledMomentum 1 (x i)
  let F := projectionForm R j₀ mag
  let X (μ : Fin D) := (w : ℂ) • projectedBefore R t u c T x (Function.update ν i μ)
  let Y (μ : Fin D) := (w : ℂ) • projectedBehind R t u c T x (Function.update ν i μ)
  let X₀ := (w₀ : ℂ) • projectedBefore R t u c (T.erase i) x ν
  let Y₀ := (w₀ : ℂ) • projectedBehind R t u c (T.erase i) x ν
  let UX (μ : Fin D) := scaleFamily (Complex.I * κ 0) (fun j => κ j) (X μ)
  let UY (μ : Fin D) := scaleFamily (Complex.I * κ 0) (fun j => -κ j) (Y μ)
  let VX (μ : Fin D) := scaleFamily (timeCoefficient μ) (fun j => transferCoefficient j μ) X₀
  let VY (μ : Fin D) := scaleFamily (timeCoefficient μ) (fun j => -transferCoefficient j μ) Y₀
  let P := aspectWeight Z x N
  let Q := aspectWeight Z x 1
  have hP : 0 < P := aspectWeight_pos Z x N
  have hQ : 1 ≤ Q := by
    calc
      1 = aspectWeight ∅ x 0 := by simp [aspectWeight]
      _ ≤ Q := aspectWeight_mono x (Finset.empty_subset Z) (Nat.zero_le 1)
  have hHQ : 0 ≤ H * Q := mul_nonneg hH.le (zero_le_one.trans hQ)
  have hiZ : i ∈ photonsOfKind c T Side.crossing := (Finset.mem_inter.mp hi).1
  have hu := softScales_mem_unitScales S hτ
  have hmono {Z' : Finset Photon} (hZ' : Z' ⊆ Z) {n : ℕ} (hn : n ≤ N) : aspectWeight Z' x n ≤ P :=
    aspectWeight_mono x hZ' hn
  have hl := photonsOfKind_erase_of_crossing hiZ (by decide : Side.crossing ≠ Side.before)
  have hr := photonsOfKind_erase_of_crossing hiZ (by decide : Side.crossing ≠ Side.after)
  have hx (μ : Fin D) : ‖X μ‖ ≤ Cx * P := by
    have h : ‖X μ‖ ≤ Cx * aspectWeight Z x Nx := (hX u hu x Z (photonsOfKind c T Side.before)
      (disjoint_photonsOfKind c T (by decide)) (Function.update ν i μ)).1
    exact h.trans (mul_le_mul_of_nonneg_left (hmono (fun _ h => h) (by dsimp [N]; omega)) hCx.le)
  have hy : ‖Y₀‖ ≤ Cy * P := by
    have h := (hY u hu x (photonsOfKind c (T.erase i) Side.crossing)
      (photonsOfKind c (T.erase i) Side.after)
      (disjoint_photonsOfKind c (T.erase i) (by decide)) ν).1
    change ‖(↑(∏ l ∈ photonsOfKind c (T.erase i) Side.crossing, u l) : ℂ) •
      projectedBehind R t u c (T.erase i) x ν‖ ≤
        Cy * aspectWeight (photonsOfKind c (T.erase i) Side.crossing) x Ny at h
    rw [photonsOfKind_erase] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (hmono (Finset.erase_subset _ _) (by dsimp [N]; omega)) hCy.le)
  have hk := norm_scaledMomentum_apply_bounds (x i)
  have hκQ : aspect κ ≤ Q := by
    calc
      _ = aspectWeight {i} x 1 := by simp [κ, aspectWeight]
      _ ≤ Q := aspectWeight_mono x (Finset.singleton_subset_iff.mpr hiZ) le_rfl
  have hH' : 2 * ‖(1 : 𝔄)‖ ≤ H := le_add_of_nonneg_left zero_le_one
  have hUX (μ : Fin D) : ‖UX μ‖ ≤ H * Q * (Cx * P) := by
    refine norm_scaleFamily_le _ _ _ hHQ (hx μ) fun j => ?_
    have hκ₀ : ‖Complex.I * κ 0‖ ≤ Q := by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (hk.2 0).trans hκQ
    exact (norm_scalarDual_le hκ₀ ((hk.2 j).trans hκQ)).trans
      (mul_le_mul_of_nonneg_right hH' (zero_le_one.trans hQ))
  have hVY (μ : Fin D) : ‖VY μ‖ ≤ H * Q * (Cy * P) := by
    refine norm_scaleFamily_le _ _ _ hHQ hy fun j => ?_
    have ha : ‖timeCoefficient μ‖ ≤ 1 := by by_cases h : μ = 0 <;> simp [timeCoefficient, h]
    have hb : ‖-transferCoefficient j μ‖ ≤ 1 := by by_cases h : μ = j <;> simp [transferCoefficient,
      h]
    exact (norm_scalarDual_le ha hb).trans (mul_le_mul hH' hQ zero_le_one hH.le)
  have hEX (μ : Fin D) : ‖UX μ - VX μ‖ ≤ τ * Ex * P := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hτ.1.le hEx.le) hP.le)).mpr fun j => ?_
    have he := heX S τ hτ x Z (photonsOfKind c T Side.before)
      (disjoint_photonsOfKind c T (by decide)) i hi ν μ j
    simp only [Pi.sub_apply, UX, VX, scaleFamily, X, X₀, projectedBefore, Pi.smul_apply, halfBefore,
      photonsOfKind_erase c T Side.crossing i, hl]
    exact he.trans (mul_le_mul_of_nonneg_left (hmono (fun _ h => h) (by dsimp [N]; omega))
      (mul_nonneg hτ.1.le hEx.le))
  have hEY (μ : Fin D) : ‖UY μ - VY μ‖ ≤ τ * Ey * P := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hτ.1.le hEy.le) hP.le)).mpr fun j => ?_
    have he := heY S τ hτ x Z (photonsOfKind c T Side.after)
      (disjoint_photonsOfKind c T (by decide)) i hi ν μ j
    simp only [Pi.sub_apply, UY, VY, scaleFamily, Y, Y₀, projectedBehind, Pi.smul_apply,
      ← reverseTransfer_smul, norm_reverseTransfer_sub, halfBehind,
      photonsOfKind_erase c T Side.crossing i, hr]
    exact he.trans (mul_le_mul_of_nonneg_left (hmono (fun _ h => h) (by dsimp [N]; omega))
      (mul_nonneg hτ.1.le hEy.le))
  calc
    _ = ‖(∑ μ, F (Y μ) (X μ)) - (κ 0 ^ 2)⁻¹ * F Y₀ X₀‖ :=
      norm_projectedHalves_sub_eq R j₀ hD t ht S τ hτ c T mag x ν i hi
    _ ≤ 256 * (D : ℝ) * (K * ((τ * Ey * P) * (H * Q * (Cx * P)) +
        (H * Q * (Cy * P)) * (τ * Ex * P))) :=
      norm_sum_sub_le R j₀ mag κ hk.1 K hK.le (hform mag) Y X Y₀ X₀ _ _ _ _ hUX hVY hEX hEY
    _ = τ * C * aspectWeight Z x (1 + N + N) := by
      rw [aspectWeight_add Z x (1 + N) N, aspectWeight_add Z x 1 N]
      change _ = τ * C * (Q * P * P)
      dsimp only [C]
      ring

end

end QED.FourLoop.GroupV.SoftLimit
